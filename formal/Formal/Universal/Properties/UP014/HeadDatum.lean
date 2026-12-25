import Formal.Universal.Properties.UP014.Definition
import Formal.Universal.Properties.UP007.CheckTransition

set_option autoImplicit false

namespace Formal.Universal.Properties.UP014.HeadDatum

open UP007.HeadStake
open TxModels Support.Continuations
open CardanoLedgerApi.IsData.Class (IsData toTerm)
open CardanoLedgerApi.V3 (ScriptContext StakingCredential)
open CardanoLedgerApi.V2.Contexts (txInfoOutputsToListData)
open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open UP013.VestingRange.Composition (unitHalt)

/-- A sufficient condition for the encoded replacement family. The head's
    address, value, reference script and the complete output tail stay fixed. -/
def DatumChange (p : Program) : Prop :=
  ∀ (f : Frame) (red dat : Data) (stake : Option StakingCredential)
      (os : List Data) (replacement : Data),
    (∀ x y z : Data, replacement ≠ .Constr 2 [.Constr 0 [x,y,z]]) →
    transfer (start p f red dat (script f.h stake) os)
      (start p {f with outDatum := replacement} red dat (script f.h stake) os) .Error

open UP007.SignedTransition
open UP013.VestingRange
open UP013.VestingRange.Signer (advance prefixOfAdvance)
open PlutusCore.UPLC.CekMachine (State)

def atDatum (prog : Program) (f : Frame) (i : Input) (addr : Data) (os : List Data) : State :=
  address (ready .progress (initial prog f i addr os)) true

def compared (s : State) := answer s 142

/-- The program compares the entire first datum against a three-field inline
    datum. The queue elements are arbitrary raw data. -/
structure Comparison (s : State) (actual expected : Data) : Prop where
  test : advance 142 s = some (compared s (actual == expected))
  finish : ∀ b, advance 13 (compared s b) = some (if b then unitHalt else .Error)

/-- Only the datum check needs the suffix beyond a matched script address. -/
structure PathsWithDatum (prog : Program) : Prop where
  paths : Paths prog
  empty : ∀ (f : Frame) (i : Input) a os, i.mode = .progress → i.queue = .List [] →
    Support.runFor (atDatum prog f i a os) 155 = some .Error
  next : ∀ (f : Frame) (i : Input) a os, i.mode = .progress → ∀ lead rest,
    i.queue = .List (lead :: rest) →
    Comparison (atDatum prog f i a os) f.outDatum
      (.Constr 2 [.Constr 0 [lead, .List rest, .I (i.amount + 1)]])

theorem rejectsChange {prog : Program} (c : PathsWithDatum prog) : DatumChange prog := by
  intro f red dat stake os replacement different
  apply afterAddress c.paths
  intro i mode xs shape
  cases xs with
  | nil => exact impossible (c.empty f i _ os mode shape)
  | cons lead rest =>
    have left := c.next f i (script f.h stake) os mode lead rest shape
    have right := c.next {f with outDatum := replacement} i (script f.h stake) os mode lead rest shape
    have changed := right.test
    have mismatch : (replacement == Data.Constr 2 [.Constr 0 [lead, .List rest, .I (i.amount + 1)]]) = false :=
      beq_eq_false_iff_ne.mpr (different _ _ _)
    simp only [mismatch] at changed
    apply Composition.paired_prefix (prefixOfAdvance left.test) (prefixOfAdvance changed)
    apply Composition.paired_prefix (prefixOfAdvance (left.finish _)) (prefixOfAdvance (right.finish false))
    intro fuel _
    cases fuel <;> rfl

/-- The redirect guard rules out a key head. The first script output receives
    the exact six-field datum with an empty asset list. -/
theorem applies (prog : Program) (cpath : PathsWithDatum prog)
    (hash : ByteString) (bound : Nat) (valid : ScriptContext → Bool) :
    UP014.statement valid
      (fun c => cekExecuteProgram prog [toTerm c] bound = .Halt (.VCon .Unit))
      (fun c => Support.rejectedWithin prog [toTerm c] bound) (TxM016.spend hash) := by
  intro q c1 c2 fromTime untilTime recovery _ accepted redirected _ _
  obtain ⟨own, other, d, first, os, sp, inputs, refs, adr, outs, _, layout⟩ :=
    FirstOutput.covered hash q
  let c := TxM016.spend hash q
  rcases layout with ⟨k, hk⟩ | ⟨sc, hs⟩
  · exact False.elim (keyImpossible (certificate cpath.paths).keyTail sp inputs refs adr outs k hk accepted redirected)
  let f := frame hash c own other first
  let replacement := emptyVestingDatum c1 c2 fromTime untilTime recovery
  let changed := {first with txOutDatum := .OutputDatum replacement}
  have out : c.scriptContextTxInfo.txInfoOutputs = first :: os := outs
  have matched : isContinuation c first = true := by
    simp [c, isContinuation, ownInput?, sp, inputs, adr, hs]
  have exactChange : replaceDatum c replacement = withOutputs c (changed :: os) := by
    simp only [replaceDatum, changeContinuation, out, changeFirst, matched, if_true, changed]
  have enc := encode hash c own other d sp inputs refs adr
  change cekExecuteProgram prog [toTerm (withOutputs c c.scriptContextTxInfo.txInfoOutputs)]
    bound = unitHalt at accepted
  rw [out, enc, hs] at accepted
  change Support.rejectedWithin prog [toTerm (replaceDatum c replacement)] bound
  rw [exactChange, enc]
  have sameAddress : changed.txOutAddress = ⟨.ScriptCredential hash, sc⟩ := hs
  rw [sameAddress]
  refine (atBound (rejectsChange cpath f c.scriptContextRedeemer d sc (txInfoOutputsToListData os)
    (.Constr 2 [replacement]) ?_) accepted).2 rfl
  intro x y z eq
  unfold replacement emptyVestingDatum at eq
  cases eq

/-- Only UP-014 asks the supplied program to certify the comparison after
    the address check. No test on the queue assumes a typed element. -/
macro "checkDatumTransition " prog:term : tactic =>
  `(tactic|
    (constructor
     · checkSignedTransition $prog
     · rintro f ⟨m, tag, k, w, n, tail⟩ a os mode shape
       dsimp only at mode shape
       subst m w
       rfl
     · rintro f ⟨m, tag, k, w, n, tail⟩ a os mode lead rest shape
       dsimp only at mode shape
       subst m w
       exact ⟨rfl, by intro b; cases b <;> rfl⟩))

end Formal.Universal.Properties.UP014.HeadDatum
