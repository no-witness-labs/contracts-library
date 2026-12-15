import Formal.Universal.Properties.UP011.Definition
import Formal.Universal.Properties.FirstOutput

set_option autoImplicit false

namespace Formal.Universal.Properties.UP011.FirstPayment

open CardanoLedgerApi.IsData.Class (IsData toTerm)
open CardanoLedgerApi.V3 (ScriptContext TxOut TxInInfo Credential)
open PlutusCore.Data (Data)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open Support (rejectedWithin acceptance_excludes_rejection)
open FirstOutput

/-- A stronger sufficient condition for first-output checks. Every key and
    every different script must explicitly error, even with further returns. -/
def Certificate (p : Program) (n : Nat) : Prop :=
  ∀ (h k : ByteString) (ref red datum stake : Data) (own ins info fields outs : List Data),
    errorAt p n (envelope h ref red datum own ins info fields outs (.Constr 0 [.B k]) stake) ∧
    (h ≠ k → errorAt p n (envelope h ref red datum own ins info fields outs (.Constr 1 [.B k]) stake))

private theorem mismatch {program : Program} {n fuel : Nat} {hash : ByteString}
    (cert : Certificate program n) (enough : n ≤ fuel)
    (c : ScriptContext) (own : TxInInfo) (other : List TxInInfo)
    (d : Data) (first : TxOut) (os : List TxOut)
    (sp : c.scriptContextScriptInfo = .SpendingScript own.txInInfoOutRef (some d))
    (inputs : c.scriptContextTxInfo.txInfoInputs = own :: other)
    (refs : c.scriptContextTxInfo.txInfoReferenceInputs = [])
    (adr : own.txInInfoResolved.txOutAddress = ⟨.ScriptCredential hash, none⟩)
    (outs : c.scriptContextTxInfo.txInfoOutputs = first :: os)
    (different : Credential.ScriptCredential hash ≠ first.txOutAddress.addressCredential) :
    rejectedWithin program [toTerm c] fuel := by
  rw [encoded hash c own other d first os sp inputs refs adr outs]
  apply rejectedAt _ enough
  cases eq : first.txOutAddress.addressCredential with
  | PubKeyCredential k => exact (cert hash k _ _ _ _ _ _ _ _ _).1
  | ScriptCredential k =>
    rw [eq] at different
    exact (cert hash k _ _ _ _ _ _ _ _ _).2 (fun same => different (congrArg Credential.ScriptCredential same))

/-- An accepted baseline must return to its script first. The original
    difference guard then forces a mismatched payment on the changed head. -/
theorem applies (p : Program) (steps bound : Nat) (h : ByteString) (valid : ScriptContext → Bool)
    (enough : steps ≤ bound) (cert : Certificate p steps) :
    statement valid (fun c => cekExecuteProgram p [toTerm c] bound = .Halt (.VCon .Unit))
      (fun c => rejectedWithin p [toTerm c] bound) (TxModels.TxM016.spend h) := by
  intro q replacement _ accepted _ different _
  obtain ⟨own, other, d, first, os, sp, inputs, refs, adr, outs, _, _⟩ := covered h q
  let c := TxModels.TxM016.spend h q
  have same : Credential.ScriptCredential h = first.txOutAddress.addressCredential := by
    apply Classical.byContradiction
    intro bad
    exact acceptance_excludes_rejection _ _ _ accepted
      (mismatch cert enough c own other d first os sp inputs refs adr outs bad)
  have matched : isContinuation c first = true := by
    simp [isContinuation, Support.Continuations.isContinuation, Support.Continuations.ownInput?,
      c, sp, inputs, adr, ← same]
  have found : firstContinuation? c = some first := by
    unfold firstContinuation? Support.Continuations.firstContinuation?
    rw [show c.scriptContextTxInfo.txInfoOutputs = first :: os from outs]
    exact List.find?_cons_of_pos matched
  have changed : Credential.ScriptCredential h ≠ replacement := by
    rw [show firstContinuation? (TxModels.TxM016.spend h q) = some first from found] at different
    simpa [← same] using different
  let out := {first with txOutAddress := {first.txOutAddress with addressCredential := replacement}}
  have rejected := mismatch cert enough (withOutputs c (out :: os)) own other d out os
    sp inputs refs adr rfl changed
  unfold changeContinuation Support.Continuations.changeContinuation
  rw [outs]
  simp only [Support.Continuations.changeFirst,
    show Support.Continuations.isContinuation (TxModels.TxM016.spend h q) first = true from matched, if_true]
  exact rejected

end Formal.Universal.Properties.UP011.FirstPayment
