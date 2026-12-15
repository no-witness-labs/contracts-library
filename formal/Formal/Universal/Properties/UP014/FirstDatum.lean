import Formal.Universal.Properties.UP014.Definition
import Formal.Universal.Properties.FirstOutput

set_option autoImplicit false

namespace Formal.Universal.Properties.UP014.FirstDatum

open CardanoLedgerApi.IsData.Class (IsData toTerm)
open CardanoLedgerApi.V3 (ScriptContext TxOut TxInInfo Credential StakingCredential)
open PlutusCore.Data (Data)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open Support (rejectedWithin acceptance_excludes_rejection)
open Support.Continuations
open FirstOutput

/-- A sufficient condition for this encoded family. The full suffix, value,
    staking field and datum of the input remain arbitrary. -/
def Certificate (p : Program) (n : Nat) : Prop :=
  ∀ (h k : ByteString) (ref red datum stake value : Data) (own ins info fields outs : List Data)
      (c1 c2 : Credential) (start finish recovery : Int),
    errorAt p n (envelope h ref red datum own ins info fields outs (.Constr 0 [.B k]) (.Constr 1 [])) ∧
    errorAt p n (envelope h ref red datum own ins info
      (value :: .Constr 2 [emptyVestingDatum c1 c2 start finish recovery] :: fields)
      outs (.Constr 1 [.B h]) stake)

private theorem rejectBad {program : Program} {n fuel : Nat} {hash : ByteString}
    (cert : Certificate program n) (enough : n ≤ fuel)
    (c : ScriptContext) (own : TxInInfo) (other : List TxInInfo)
    (d : Data) (first : TxOut) (os : List TxOut)
    (sp : c.scriptContextScriptInfo = .SpendingScript own.txInInfoOutRef (some d))
    (inputs : c.scriptContextTxInfo.txInfoInputs = own :: other)
    (refs : c.scriptContextTxInfo.txInfoReferenceInputs = [])
    (adr : own.txInInfoResolved.txOutAddress = ⟨.ScriptCredential hash, none⟩)
    (outs : c.scriptContextTxInfo.txInfoOutputs = first :: os)
    (c1 c2 : Credential) (start finish recovery : Int)
    (bad : (∃ k, first.txOutAddress = ⟨.PubKeyCredential k, none⟩) ∨
       ∃ sc, first.txOutAddress = ⟨.ScriptCredential hash, sc⟩ ∧
         first.txOutDatum = .OutputDatum (emptyVestingDatum c1 c2 start finish recovery)) :
    rejectedWithin program [toTerm c] fuel := by
  rw [encoded hash c own other d first os sp inputs refs adr outs]
  apply rejectedAt _ enough
  rcases bad with ⟨k, hk⟩ | ⟨sc, hs, hd⟩
  · rw [hk]
    exact (cert hash k _ _ _ (.I 0) (.I 0) _ _ _ _ _ c1 c2 start finish recovery).1
  · rw [hs]
    unfold fields
    rw [hd]
    exact (cert hash hash _ _ _ (IsData.toData sc) (IsData.toData first.txOutValue)
      _ _ _ [IsData.toData first.txOutReferenceScript] _ c1 c2 start finish recovery).2

/-- An accepted baseline must have a script payment first. This is the
    matched return, so the six-field encoding with the empty asset list
    changes its inline datum and preserves the entire suffix. -/
theorem applies (p : Program) (steps bound : Nat) (h : ByteString) (valid : ScriptContext → Bool)
    (enough : steps ≤ bound) (cert : Certificate p steps) :
    statement valid (fun c => cekExecuteProgram p [toTerm c] bound = .Halt (.VCon .Unit))
      (fun c => rejectedWithin p [toTerm c] bound) (TxModels.TxM016.spend h) := by
  intro q c1 c2 start finish recovery _ accepted _ _ _
  obtain ⟨own, other, d, first, os, sp, inputs, refs, adr, outs, _, layout⟩ := covered h q
  let c := TxModels.TxM016.spend h q
  rcases layout with key | ⟨sc, script⟩
  · exact False.elim (acceptance_excludes_rejection _ _ _ accepted
      (rejectBad cert enough c own other d first os sp inputs refs adr outs
        c1 c2 start finish recovery (.inl key)))
  have matched : isContinuation (TxModels.TxM016.spend h q) first = true := by
    simp [isContinuation, ownInput?, sp, inputs, adr, script]
  let out := {first with txOutDatum := .OutputDatum (emptyVestingDatum c1 c2 start finish recovery)}
  have rejected := rejectBad cert enough (withOutputs c (out :: os)) own other d out os
    sp inputs refs adr rfl c1 c2 start finish recovery (.inr ⟨sc, script, rfl⟩)
  simp only [replaceDatum, changeContinuation, outs, changeFirst, matched, if_true]
  exact rejected

end Formal.Universal.Properties.UP014.FirstDatum
