import Formal.Universal.Properties.UP008.Definition
import Formal.Universal.Properties.FirstOutput

set_option autoImplicit false

namespace Formal.Universal.Properties.UP008.FirstJunk

open CardanoLedgerApi.IsData.Class (IsData toTerm)
open CardanoLedgerApi.V3 (ScriptContext TxOut StakingCredential TxInInfo TxOutRef validScriptContext)
open PlutusCore.Data (Data)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open Formal.Universal.Support (rejectedWithin acceptance_excludes_rejection)
open Formal.Universal.Support.Continuations
open Formal.Universal.TxModels
open Formal.Universal.Properties.UP008
open Formal.Universal.Properties.FirstOutput

def junk : Data × Data := (.B lastPolicy, .Map [(.B lastPolicy, .I 1)])

/-- The script must reject a key first payment or a script first payment
    with the appended asset. A pre-existing policy must precede that asset. -/
def Certificate (p : Program) (n : Nat) : Prop :=
  ∀ (h k : ByteString) (ref red datum stake : Data) (own ins info fields outs : List Data)
      (ada : Int) (policy name : ByteString) (qty : Int),
    let basic : Data × Data := (.B "", .Map [(.B "", .I ada)])
    let token : Data × Data := (.B policy, .Map [(.B name, .I qty)])
    errorAt p n (envelope h ref red datum own ins info fields outs (.Constr 0 [.B k]) (.Constr 1 [])) ∧
    errorAt p n (envelope h ref red datum own ins info (.Map [basic, junk] :: fields)
      outs (.Constr 1 [.B h]) stake) ∧
    (policy < lastPolicy → errorAt p n (envelope h ref red datum own ins info
      (.Map [basic, token, junk] :: fields) outs (.Constr 1 [.B h]) stake))

variable {program : Program} {n fuel : Nat} {hash : ByteString}

private def rejects (program : Program) (fuel : Nat) (c : ScriptContext) :=
  rejectedWithin program [toTerm c] fuel

open CardanoLedgerApi.V3 (validTxInfo)
open CardanoLedgerApi.V2 (validOutputs validTxOutValue)

/-- A model-valid change has sorted output policies. -/
private theorem firstValid (c : ScriptContext) (first : TxOut) (os : List TxOut)
    (outs : c.scriptContextTxInfo.txInfoOutputs = first :: os)
    (ok : validScriptContext c = true) : validTxOutValue first.txOutValue = true := by
  simp only [validScriptContext, validTxInfo, Bool.and_eq_true] at ok
  have hv : validOutputs c.scriptContextTxInfo.txInfoOutputs = true :=
    by grind only
  rw [outs] at hv
  exact (Bool.and_eq_true_iff.mp hv).1

private theorem smaller (ada : Int) (p n : ByteString) (q : Int)
    (ok : validTxOutValue (List.append (TxBuilder.adaAnd ada p n q) [junk]) = true) :
    p < lastPolicy := by
  change (decide (ada > 0) && (decide (("" : ByteString) < p) && decide (q > 0) && true &&
    (decide (p < lastPolicy) && decide ((1 : Int) > 0) && true && true))) = true at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  grind only

private theorem rejectedKey (cert : Certificate program n) (enough : n ≤ fuel)
    (c : ScriptContext) (own : TxInInfo) (other : List TxInInfo)
    (d : Data) (first : TxOut) (os : List TxOut)
    (sp : c.scriptContextScriptInfo = .SpendingScript own.txInInfoOutRef (some d))
    (inputs : c.scriptContextTxInfo.txInfoInputs = own :: other)
    (refs : c.scriptContextTxInfo.txInfoReferenceInputs = [])
    (adr : own.txInInfoResolved.txOutAddress = ⟨.ScriptCredential hash, none⟩)
    (outs : c.scriptContextTxInfo.txInfoOutputs = first :: os)
    (k : ByteString) (key : first.txOutAddress = ⟨.PubKeyCredential k, none⟩) :
    rejects program fuel c := by
  unfold rejects
  rw [encoded hash c own other d first os sp inputs refs adr outs, key]
  apply rejectedAt _ enough
  exact (cert hash k _ _ _ (.I 0) _ _ _ _ _ 0 hash hash 0).1

private theorem rejectedJunk (cert : Certificate program n) (enough : n ≤ fuel)
    (c : ScriptContext) (own : TxInInfo) (other : List TxInInfo)
    (d : Data) (first : TxOut) (os : List TxOut)
    (sp : c.scriptContextScriptInfo = .SpendingScript own.txInInfoOutRef (some d))
    (inputs : c.scriptContextTxInfo.txInfoInputs = own :: other)
    (refs : c.scriptContextTxInfo.txInfoReferenceInputs = [])
    (adr : own.txInInfoResolved.txOutAddress = ⟨.ScriptCredential hash, none⟩)
    (outs : c.scriptContextTxInfo.txInfoOutputs = first :: os)
    (sc : Option StakingCredential) (script : first.txOutAddress = ⟨.ScriptCredential hash, sc⟩)
    (asset : Option SpendingShape.Asset) (ada qty : Int)
    (value : first.txOutValue = List.append (SpendingShape.outputValue asset ada qty) [junk])
    (ok : validScriptContext c = true) :
    rejects program fuel c := by
  have sorted := firstValid c first os outs ok
  rw [value] at sorted
  unfold rejects
  rw [encoded hash c own other d first os sp inputs refs adr outs, script]
  unfold fields
  rw [value]
  apply rejectedAt _ enough
  let tailFields := [IsData.toData first.txOutDatum, IsData.toData first.txOutReferenceScript]
  cases asset with
  | none =>
    exact (cert hash hash _ _ _ (IsData.toData sc) _ _ _ tailFields _ ada hash hash 0).2.1
  | some asset =>
    exact (cert hash hash _ _ _ (IsData.toData sc) _ _ _ tailFields _ ada asset.policy asset.name qty).2.2
      (smaller ada asset.policy asset.name qty sorted)

def fund (c : ScriptContext) (ref : TxOutRef) (a : Int) : ScriptContext :=
  let added : TxInInfo := ⟨ref, TxBuilder.toKey unrelatedKey (TxBuilder.adaAnd a lastPolicy lastPolicy 1)⟩
  let payment := TxBuilder.toKey unrelatedKey (TxBuilder.ada a)
  { c with scriptContextTxInfo := { c.scriptContextTxInfo with
    txInfoInputs := c.scriptContextTxInfo.txInfoInputs ++ [added]
    txInfoOutputs := c.scriptContextTxInfo.txInfoOutputs ++ [payment] } }

/-- Funding preserves the first input and appends a payment after the
    current outputs. The first matching script output alone receives the asset. -/
theorem fundFirst {c : ScriptContext} {own : TxInInfo} {other : List TxInInfo}
    {d : Data} {first : TxOut} {os : List TxOut} {sc : Option StakingCredential}
    (sp : c.scriptContextScriptInfo = .SpendingScript own.txInInfoOutRef (some d))
    (inputs : c.scriptContextTxInfo.txInfoInputs = own :: other)
    (outs : c.scriptContextTxInfo.txInfoOutputs = first :: os)
    (adr : own.txInInfoResolved.txOutAddress = ⟨.ScriptCredential hash, none⟩)
    (script : first.txOutAddress = ⟨.ScriptCredential hash, sc⟩)
    (ref : TxOutRef) (a : Int) :
    let f := fund c ref a
    let changed := {first with txOutValue := List.append first.txOutValue [junk]}
    let rest := os ++ [TxBuilder.toKey unrelatedKey (TxBuilder.ada a)]
    let more := other ++ [⟨ref, TxBuilder.toKey unrelatedKey (TxBuilder.adaAnd a lastPolicy lastPolicy 1)⟩]
    f.scriptContextTxInfo.txInfoInputs = own :: more ∧
      addJunkFrom c ref a = withOutputs f (changed :: rest) := by
  intro f changed rest more
  have fi : f.scriptContextTxInfo.txInfoInputs = own :: more := by
    simp only [f, fund, inputs, List.cons_append, more]
  have fo : f.scriptContextTxInfo.txInfoOutputs = first :: rest := by
    simp only [f, fund, outs, List.cons_append, rest]
  have fs : f.scriptContextScriptInfo = .SpendingScript own.txInInfoOutRef (some d) := sp
  have matched : isContinuation f first = true := by
    simp [isContinuation, ownInput?, fs, fi, adr, script]
  refine ⟨fi, ?_⟩
  change changeContinuation f (fun o => {o with txOutValue := List.append o.txOutValue [junk]}) = _
  simp only [changeContinuation, fo, changeFirst, matched, if_true, changed]

/-- A valid changed first output has the fixed asset after any existing
    policy. Explicit errors for this serialized shape prove the registered
    implication for all TxM-016 leaves, funding references and amounts. -/
theorem applies (p : Program) (steps bound : Nat) (h : ByteString)
    (enough : steps ≤ bound) (cert : Certificate p steps) :
    statement validScriptContext (fun c => cekExecuteProgram p [toTerm c] bound = .Halt (.VCon .Unit))
      (fun c => rejectedWithin p [toTerm c] bound) (TxM016.spend h) := by
  intro q ref a _ accepted _ ok
  obtain ⟨own, other, d, first, os, sp, inputs, refs, adr, outs,
    ⟨asset, ada, qty, value⟩, layout⟩ := covered h q
  let c := TxM016.spend h q
  rcases layout with ⟨k, key⟩ | ⟨sc, script⟩
  · exact False.elim (acceptance_excludes_rejection p _ bound accepted
      (rejectedKey cert enough c own other d first os sp inputs refs adr outs k key))
  let f := fund c ref a
  let changed := { first with txOutValue := List.append first.txOutValue [junk] }
  let rest := os ++ [TxBuilder.toKey unrelatedKey (TxBuilder.ada a)]
  let more := other ++ [⟨ref, TxBuilder.toKey unrelatedKey (TxBuilder.adaAnd a lastPolicy lastPolicy 1)⟩]
  obtain ⟨fi, exactChange⟩ := fundFirst sp inputs outs adr script ref a
  have fs : f.scriptContextScriptInfo = .SpendingScript own.txInInfoOutRef (some d) := sp
  rw [exactChange] at ok ⊢
  exact rejectedJunk cert enough _ own more d changed rest fs fi refs adr rfl sc script
    asset ada qty (by simp only [changed, value]) ok

end Formal.Universal.Properties.UP008.FirstJunk
