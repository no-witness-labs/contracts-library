import Formal.Universal.Properties.UP007.Definition
import Formal.Universal.TxModels.Definitions.TxM016
import Formal.Universal.Support.Execution

set_option autoImplicit false

namespace Formal.Universal.Properties.UP007.FirstStake

open CardanoLedgerApi.IsData.Class (IsData toTerm)
open CardanoLedgerApi.V3 (ScriptContext TxOut StakingCredential TxInInfo)
open PlutusCore.Data (Data)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (State initialState applyParams cekExecuteProgram)
open Formal.Universal.Support (runFor rejectedWithin acceptance_excludes_rejection)
open Formal.Universal.Support.Continuations
open Formal.Universal.TxModels
open Formal.Universal.Properties.UP007

/-- Spend the first input, which has this script payment credential and no
    stake. Only the first output's address is constrained. -/
def envelope (hash : ByteString) (ref redeemer dat : Data)
    (ownFields moreInputs tailData headFields moreOutputs : List Data)
    (payment stake : Data) : Data :=
  let own : Data := .Constr 0 [.Constr 1 [.B hash], .Constr 1 []]
  let resolved : Data := .Constr 0 (own :: ownFields)
  let inputs : Data := .List (.Constr 0 [ref, resolved] :: moreInputs)
  let out : Data := .Constr 0 (.Constr 0 [payment, stake] :: headFields)
  .Constr 0 [.Constr 0 (inputs :: .List [] :: .List (out :: moreOutputs) :: tailData),
             redeemer, .Constr 1 [ref, .Constr 0 [dat]]]

def errorAt (program : Program) (steps : Nat) (d : Data) : Prop :=
  let .Program _ body := program
  runFor (initialState (applyParams body [.Const (.Data d)])) steps = some .Error

def Certificate (p : Program) (n : Nat) : Prop :=
  ∀ (h k : ByteString) (ref red datum stake : Data) (own ins info fields outs : List Data),
    errorAt p n (envelope h ref red datum own ins info fields outs (.Constr 0 [.B k]) (.Constr 1 [])) ∧
    errorAt p n (envelope h ref red datum own ins info fields outs (.Constr 1 [.B h]) (.Constr 0 [stake]))

private theorem errorPersists (s : State) (n extra : Nat)
    (h : runFor s n = some .Error) : runFor s (n + extra) = some .Error := by
  induction n generalizing s with
  | zero => cases s <;> simp_all only [Nat.zero_add, runFor] <;> contradiction
  | succ n ih => cases s <;> simp_all only [Nat.succ_add, runFor]

private theorem rejectedAt {program : Program} {n fuel : Nat} {d : Data}
    (h : errorAt program n d) (enough : n ≤ fuel) :
    rejectedWithin program [.Const (.Data d)] fuel := by
  cases program with
  | Program ver body =>
    simp only [errorAt] at h
    have e := errorPersists _ n (fuel-n) h
    rw [Nat.add_sub_of_le enough] at e
    simp only [rejectedWithin, e]

private def suffix (c : ScriptContext) : List Data :=
  match IsData.toData c.scriptContextTxInfo with
  | .Constr _ (_ :: _ :: _ :: rest) => rest
  | _ => []

private def fields (o : TxOut) :=
  [IsData.toData o.txOutValue, IsData.toData o.txOutDatum, IsData.toData o.txOutReferenceScript]

private def geometry (hash : ByteString) (c : ScriptContext) : Prop :=
  ∃ (own : TxInInfo) (other : List TxInInfo) (d : Data) (first : TxOut) (os : List TxOut),
    c.scriptContextScriptInfo = .SpendingScript own.txInInfoOutRef (some d) ∧
    c.scriptContextTxInfo.txInfoInputs = own :: other ∧
    c.scriptContextTxInfo.txInfoReferenceInputs = [] ∧
    own.txInInfoResolved.txOutAddress = ⟨.ScriptCredential hash, none⟩ ∧
    c.scriptContextTxInfo.txInfoOutputs = first :: os ∧
    ((∃ k, first.txOutAddress = ⟨.PubKeyCredential k, none⟩) ∨
       ∃ sc, first.txOutAddress = ⟨.ScriptCredential hash, sc⟩)

private theorem covered (hash : ByteString) (p : TxM016.Leaves) :
    geometry hash (TxM016.spend hash p) := by
  rcases p with ⟨_, _, _, _, _, _, _, _, feeInput, outputs, _⟩
  cases outputs
  case' one first => cases first
  case' two first _ _ _ => cases first
  all_goals
    cases feeInput <;>
      refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩ <;>
      first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩

open CardanoLedgerApi.V2.Contexts (txInfoOutputsToListData)
open CardanoLedgerApi.V3.Contexts (txInfoInputsToListData)

private theorem encoded (h : ByteString) (c : ScriptContext) (own : TxInInfo)
    (other : List TxInInfo) (d : Data) (first : TxOut) (os : List TxOut)
    (sp : c.scriptContextScriptInfo = .SpendingScript own.txInInfoOutRef (some d))
    (inputs : c.scriptContextTxInfo.txInfoInputs = own :: other)
    (refs : c.scriptContextTxInfo.txInfoReferenceInputs = [])
    (adr : own.txInInfoResolved.txOutAddress = ⟨.ScriptCredential h, none⟩)
    (outs : c.scriptContextTxInfo.txInfoOutputs = first :: os) :
    toTerm c = .Const (.Data (envelope h (IsData.toData own.txInInfoOutRef)
      c.scriptContextRedeemer d (fields own.txInInfoResolved)
      (txInfoInputsToListData other) (suffix c) (fields first) (txInfoOutputsToListData os)
      (IsData.toData first.txOutAddress.addressCredential)
      (IsData.toData first.txOutAddress.addressStakingCredential))) := by
  cases c
  rcases own with ⟨r, ⟨a, v, dt, sc⟩⟩
  dsimp only at *
  subst a
  rename_i info red purpose
  cases info
  dsimp only at *
  subst_vars
  rfl

variable {program : Program} {n fuel : Nat} {hash : ByteString}

private def rejects (program : Program) (fuel : Nat) (c : ScriptContext) :=
  rejectedWithin program [toTerm c] fuel

private theorem rejectBad (cert : Certificate program n) (enough : n ≤ fuel)
    (c : ScriptContext) (own : TxInInfo) (other : List TxInInfo)
    (d : Data) (first : TxOut) (os : List TxOut)
    (sp : c.scriptContextScriptInfo = .SpendingScript own.txInInfoOutRef (some d))
    (inputs : c.scriptContextTxInfo.txInfoInputs = own :: other)
    (refs : c.scriptContextTxInfo.txInfoReferenceInputs = [])
    (adr : own.txInInfoResolved.txOutAddress = ⟨.ScriptCredential hash, none⟩)
    (outs : c.scriptContextTxInfo.txInfoOutputs = first :: os)
    (bad : (∃ k, first.txOutAddress = ⟨.PubKeyCredential k, none⟩) ∨
       ∃ sc, first.txOutAddress = ⟨.ScriptCredential hash, some sc⟩) :
    rejects program fuel c := by
  unfold rejects
  rw [encoded hash c own other d first os sp inputs refs adr outs]
  apply rejectedAt _ enough
  rcases bad with ⟨k, hk⟩ | ⟨s, hs⟩
  · rw [hk]
    exact (cert hash k _ _ _ (.I 0) _ _ _ _ _).1
  · rw [hs]
    exact (cert hash hash _ _ _ (IsData.toData s) _ _ _ _ _).2

/-- The certificate is checked on a more general input domain. It forces
    rejection of a replacement in any valid original TxM-016 context. -/
theorem applies (p : Program) (steps bound : Nat) (h : ByteString) (valid : ScriptContext → Bool)
    (enough : steps ≤ bound) (cert : Certificate p steps) :
    statement valid (fun c => cekExecuteProgram p [toTerm c] bound = .Halt (.VCon .Unit))
      (fun c => rejectedWithin p [toTerm c] bound) (TxM016.spend h) := by
  intro q replacement _ accepted _ different _
  obtain ⟨own, other, d, first, os, sp, inputs, refs, adr, outs, layout⟩ := covered h q
  let c := TxM016.spend h q
  have impossible := acceptance_excludes_rejection p _ bound accepted
  have baseline : first.txOutAddress = ⟨.ScriptCredential h, none⟩ := by
    rcases layout with key | ⟨_ | s, hfirst⟩
    · exact False.elim (impossible (rejectBad cert enough c own other d first os sp inputs refs adr outs (.inl key)))
    · exact hfirst
    · exact False.elim (impossible (rejectBad cert enough c own other d first os sp inputs refs adr outs (.inr ⟨s, hfirst⟩)))
  have matched : isContinuation (TxM016.spend h q) first = true := by
    simp [isContinuation, ownInput?, sp, inputs, adr, baseline]
  have found : firstContinuation? (TxM016.spend h q) = some first := by
    simp [firstContinuation?, outs, matched]
  cases replacement with
  | none => simp [found, baseline] at different
  | some s =>
    let changed := { first with txOutAddress := {first.txOutAddress with addressStakingCredential := some s} }
    have reject : rejects p bound (withOutputs c (changed :: os)) :=
      rejectBad cert enough (withOutputs c (changed :: os)) own other d changed os
        sp inputs refs adr rfl (.inr ⟨s, by simp [changed, baseline]⟩)
    simp only [changeContinuation, outs, changeFirst, matched, if_true]
    exact reject

end Formal.Universal.Properties.UP007.FirstStake
