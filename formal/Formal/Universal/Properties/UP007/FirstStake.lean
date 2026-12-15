import Formal.Universal.Properties.UP007.Definition
import Formal.Universal.Properties.FirstOutput

set_option autoImplicit false

namespace Formal.Universal.Properties.UP007.FirstStake

open CardanoLedgerApi.IsData.Class (IsData toTerm)
open CardanoLedgerApi.V3 (ScriptContext TxOut StakingCredential TxInInfo)
open PlutusCore.Data (Data)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open Formal.Universal.Support (rejectedWithin acceptance_excludes_rejection)
open Formal.Universal.Support.Continuations
open Formal.Universal.TxModels
open Formal.Universal.Properties.UP007
open Formal.Universal.Properties.FirstOutput

def Certificate (p : Program) (n : Nat) : Prop :=
  ∀ (h k : ByteString) (ref red datum stake : Data) (own ins info fields outs : List Data),
    errorAt p n (envelope h ref red datum own ins info fields outs (.Constr 0 [.B k]) (.Constr 1 [])) ∧
    errorAt p n (envelope h ref red datum own ins info fields outs (.Constr 1 [.B h]) (.Constr 0 [stake]))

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
  obtain ⟨own, other, d, first, os, sp, inputs, refs, adr, outs, _, layout⟩ := covered h q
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
