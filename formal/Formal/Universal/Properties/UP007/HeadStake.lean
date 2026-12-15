import Formal.Universal.Properties.UP007.Definition
import Formal.Universal.Properties.FirstOutput
import Formal.Universal.Properties.UP013.VestingRange.Composition

/-! A sufficient condition for the full stake check on the shared spending model.
An accepted key payment must survive changes to the output tail. An accepted first
script payment must explicitly reject a different stake at the same fuel. -/

set_option autoImplicit false

namespace Formal.Universal.Properties.UP007.HeadStake

open TxModels Support.Continuations
open CardanoLedgerApi.IsData.Class (IsData toTerm)
open CardanoLedgerApi.V3 (ScriptContext TxOut TxInInfo StakingCredential)
open CardanoLedgerApi.V2.Contexts (txInfoOutputsToListData)
open CardanoLedgerApi.V3.Contexts (txInfoInputsToListData)
open CardanoLedgerApi.V1.Contexts (txInfoSignatoriesToListData)
open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (State initialState applyParams runSteps cekExecuteProgram)
open UP013.VestingRange.Composition (unitHalt)

/-- Separate the first output address and tail from the fields that stay fixed.
    Exposing the signer list allows equal-cost comparisons without bounding its length. -/
structure Frame where
  h : ByteString
  ref : Data
  ownValue : Data
  ownRest : List Data
  moreInputs : List Data
  fee : Data
  mint : Data
  certs : Data
  wdrl : Data
  range : Data
  signers : List ByteString
  rest : List Data
  value : Data
  outDatum : Data
  refScript : Data

def arg (f : Frame) (red dat addr : Data) (os : List Data) : Data :=
  let own : Data := .Constr 0 [.Constr 1 [.B f.h], .Constr 1 []]
  let resolved : Data := .Constr 0 (own :: f.ownValue :: f.ownRest)
  let inputs : Data := .List (.Constr 0 [f.ref, resolved] :: f.moreInputs)
  let out : Data := .Constr 0 [addr, f.value, f.outDatum, f.refScript]
  let info : Data := .Constr 0 (inputs :: .List [] :: .List (out :: os) ::
    f.fee :: f.mint :: f.certs :: f.wdrl :: f.range ::
    .List (txInfoSignatoriesToListData f.signers) :: f.rest)
  .Constr 0 [info, red, .Constr 1 [f.ref, .Constr 0 [dat]]]

def start (prog : Program) (f : Frame) (red dat addr : Data) (os : List Data) : State :=
  let .Program _ body := prog
  initialState (applyParams body [.Const (.Data (arg f red dat addr os))])

def key (k : ByteString) : Data := .Constr 0 [.Constr 0 [.B k], .Constr 1 []]
def script (h : ByteString) (sc : Option StakingCredential) : Data :=
  .Constr 0 [.Constr 1 [.B h], IsData.toData sc]

def transfer (original changed expected : State) : Prop :=
  ∀ fuel, runSteps default original fuel = unitHalt → Support.runFor changed fuel = some expected

def KeyTail (prog : Program) : Prop :=
  ∀ (f : Frame) (red dat : Data) (k : ByteString) (os os' : List Data),
    transfer (start prog f red dat (key k) os) (start prog f red dat (key k) os') unitHalt

structure Certificate (prog : Program) : Prop where
  keyTail : KeyTail prog
  stake : ∀ (f : Frame) (red dat : Data) (old new : Option StakingCredential) (os : List Data),
    (old == new) = false →
    transfer (start prog f red dat (script f.h old) os) (start prog f red dat (script f.h new) os) .Error

def frame (hash : ByteString) (c : ScriptContext) (own : TxInInfo)
    (other : List TxInInfo) (o : TxOut) : Frame :=
  let tx := c.scriptContextTxInfo
  { h := hash
    ref := IsData.toData own.txInInfoOutRef
    ownValue := IsData.toData own.txInInfoResolved.txOutValue
    ownRest := [IsData.toData own.txInInfoResolved.txOutDatum,
      IsData.toData own.txInInfoResolved.txOutReferenceScript]
    moreInputs := txInfoInputsToListData other
    fee := .I tx.txInfoFee
    mint := IsData.toData tx.txInfoMint
    certs := IsData.toData tx.txInfoTxCerts
    wdrl := IsData.toData tx.txInfoWdrl
    range := IsData.toData tx.txInfoValidRange
    signers := tx.txInfoSignatories
    rest := (FirstOutput.suffix c).drop 6
    value := IsData.toData o.txOutValue
    outDatum := IsData.toData o.txOutDatum
    refScript := IsData.toData o.txOutReferenceScript }

/-- Frame construction ignores the head address and the output tail. -/
theorem encode (hash : ByteString) (c : ScriptContext) (own : TxInInfo)
    (other : List TxInInfo) (d : Data)
    (sp : c.scriptContextScriptInfo = .SpendingScript own.txInInfoOutRef (some d))
    (inputs : c.scriptContextTxInfo.txInfoInputs = own :: other)
    (refs : c.scriptContextTxInfo.txInfoReferenceInputs = [])
    (adr : own.txInInfoResolved.txOutAddress = ⟨.ScriptCredential hash, none⟩)
    (o : TxOut) (os : List TxOut) :
    toTerm (withOutputs c (o :: os)) =
      .Const (.Data (arg (frame hash c own other o) c.scriptContextRedeemer d
        (IsData.toData o.txOutAddress) (txInfoOutputsToListData os))) := by
  rw [FirstOutput.encoded hash (withOutputs c (o :: os)) own other d o os
    sp inputs refs adr rfl]
  rfl

theorem atBound {p : Program} {f g : Frame} {red dat a b : Data}
    {xs ys : List Data} {fuel : Nat} {s : State}
    (step : transfer (start p f red dat a xs) (start p g red dat b ys) s)
    (accepted : cekExecuteProgram p [.Const (.Data (arg f red dat a xs))] fuel = unitHalt) :
    (s = unitHalt → ¬ Support.rejectedWithin p [.Const (.Data (arg g red dat b ys))] fuel) ∧
    (s = .Error → Support.rejectedWithin p [.Const (.Data (arg g red dat b ys))] fuel) := by
  cases p with
  | Program v body =>
    have result := step fuel accepted
    unfold start at result
    constructor <;> intro eq <;> simp [Support.rejectedWithin, result, eq, unitHalt]

/-- If a key payment comes first, the redirect changes only later outputs.
    Preservation of acceptance on those tails contradicts the redirect guard. -/
theorem keyImpossible {prog : Program} {hash : ByteString} {bound : Nat}
    {c : ScriptContext} {own : TxInInfo} {other : List TxInInfo}
    {d : Data} {first : TxOut} {os : List TxOut}
    (tail : KeyTail prog)
    (sp : c.scriptContextScriptInfo = .SpendingScript own.txInInfoOutRef (some d))
    (inputs : c.scriptContextTxInfo.txInfoInputs = own :: other)
    (refs : c.scriptContextTxInfo.txInfoReferenceInputs = [])
    (adr : own.txInInfoResolved.txOutAddress = ⟨.ScriptCredential hash, none⟩)
    (outs : c.scriptContextTxInfo.txInfoOutputs = first :: os)
    (k : ByteString) (hk : first.txOutAddress = ⟨.PubKeyCredential k, none⟩)
    (accepted : cekExecuteProgram prog [toTerm c] bound = unitHalt)
    (redirected : Support.rejectedWithin prog [toTerm (redirectContinuations c)] bound) : False := by
  have input : ownInput? c = some own := by simp [ownInput?, sp, inputs]
  have same : ∃ ys, redirectContinuations c = withOutputs c (first :: ys) := by
    simp [redirectContinuations, input, outs, hk, adr]
    exact ⟨_, rfl⟩
  obtain ⟨ys, hy⟩ := same
  have enc := encode hash c own other d sp inputs refs adr
  change cekExecuteProgram prog [toTerm (withOutputs c c.scriptContextTxInfo.txInfoOutputs)]
    bound = unitHalt at accepted
  rw [outs, enc, hk] at accepted
  rw [hy, enc, hk] at redirected
  exact (atBound (tail (frame hash c own other first) c.scriptContextRedeemer d k
    (txInfoOutputsToListData os) (txInfoOutputsToListData ys)) accepted).1 rfl redirected

/-- A key head contradicts redirect rejection, even when a later output is a continuation.
    A script head is the exact output selected by the stake mutation. -/
theorem applies (prog : Program) (cert : Certificate prog) (hash : ByteString) (bound : Nat)
    (valid : ScriptContext → Bool) :
    UP007.statement valid
      (fun c => cekExecuteProgram prog [toTerm c] bound = .Halt (.VCon .Unit))
      (fun c => Support.rejectedWithin prog [toTerm c] bound) (TxM016.spend hash) := by
  intro q replacement _ accepted redirected different _
  obtain ⟨own, other, d, first, os, sp, inputs, refs, adr, outs, _, layout⟩ :=
    FirstOutput.covered hash q
  rcases layout with ⟨k, hk⟩ | ⟨old, hs⟩
  · exact False.elim (keyImpossible cert.keyTail sp inputs refs adr outs k hk accepted redirected)
  let c := TxM016.spend hash q
  let f := frame hash c own other first
  have input : ownInput? c = some own := by simp [c, ownInput?, sp, inputs]
  have enc := encode hash c own other d sp inputs refs adr
  change cekExecuteProgram prog [toTerm (withOutputs c c.scriptContextTxInfo.txInfoOutputs)]
    bound = unitHalt at accepted
  have out : c.scriptContextTxInfo.txInfoOutputs = first :: os := outs
  rw [out, enc] at accepted
  have matched : isContinuation c first = true := by simp [isContinuation, input, hs, adr]
  have found : firstContinuation? c = some first := by simp [firstContinuation?, out, matched]
  change (firstContinuation? c).any
    (fun o => o.txOutAddress.addressStakingCredential == replacement) = false at different
  rw [found] at different
  simp only [Option.any, hs] at different
  let new := {first with txOutAddress :=
    {first.txOutAddress with addressStakingCredential := replacement}}
  have newAddr : new.txOutAddress = ⟨.ScriptCredential hash, replacement⟩ := by simp [new, hs]
  have changed : changeContinuation c (fun o => {o with txOutAddress :=
      {o.txOutAddress with addressStakingCredential := replacement}}) =
      withOutputs c (new :: os) := by
    simp only [changeContinuation, out, changeFirst, matched, if_true, new]
  rw [hs] at accepted
  change Support.rejectedWithin prog [toTerm (changeContinuation c (fun o =>
    {o with txOutAddress := {o.txOutAddress with addressStakingCredential := replacement}}))] bound
  rw [changed, enc, newAddr]
  exact (atBound (cert.stake f c.scriptContextRedeemer d old replacement
    (txInfoOutputsToListData os) different) accepted).2 rfl

end Formal.Universal.Properties.UP007.HeadStake
