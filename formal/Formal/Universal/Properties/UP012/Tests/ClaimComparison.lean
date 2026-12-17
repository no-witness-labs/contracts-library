import Formal.Universal.Properties.UP012.Tests.ClaimWidth
import Formal.Universal.Properties.ContinuationCheck

namespace Formal.Universal.Properties.UP012.Tests.ClaimWidth

open CardanoLedgerApi.V3 (validScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open TxModels.OutputAcceptance (Case)
open TxModels
open Support (ledgerFuel)
open ContinuationCheck (accepts rejects bytes isUnit unitSound errors errorSound)

/-- Require separate support for both signer counts and a refutation of the union.
    The one-signer universal is checked separately by the registered Claim proof. -/
def comparison (pin : Case) : Prop :=
  let program := pin.target.1
  let accept := accepts program ledgerFuel
  let single := TxM007.claim (ContinuationCheck.claim pin.target.2)
  applicability validScriptContext accept TxM007.claim ∧
  rejects program ledgerFuel (withoutFirstSigner single) ∧
  applicability validScriptContext accept prefixed ∧
  ¬ statement validScriptContext accept (rejects program ledgerFuel) optional

private def matched (pin : Case) : Bool :=
  let (program, hash) := pin.target
  let p := ContinuationCheck.claim hash
  let single := TxM007.claim p
  let extra := prefixed (p, bytes 28 1)
  validScriptContext single &&
    validScriptContext (withoutFirstSigner single) &&
    errors program ledgerFuel (withoutFirstSigner single) &&
    isUnit (cekExecuteProgram program [toTerm single] ledgerFuel) &&
    validScriptContext extra &&
    isUnit (cekExecuteProgram program [toTerm extra] ledgerFuel)

private theorem ofMatched (pin : Case) (h : matched pin = true) : comparison pin := by
  simp only [matched, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨valid, changed⟩, rejected⟩, accepted⟩, validExtra⟩, acceptedExtra⟩ := h
  let p := ContinuationCheck.claim pin.target.2
  let q := (p, bytes 28 1)
  refine ⟨premises_apply _ _ _ p valid (unitSound _ accepted) (List.cons_ne_nil _ _) changed,
    errorSound _ _ _ rejected,
    premises_apply _ _ _ q validExtra (unitSound _ acceptedExtra) (List.cons_ne_nil _ _) valid, ?_⟩
  intro all
  exact acceptedRemoval_refutes pin.target.1 ledgerFuel validScriptContext prefixed q
    validExtra (unitSound _ acceptedExtra) (List.cons_ne_nil _ _) valid (unitSound _ accepted)
    ((statement_iff _ _ _).mp all).2

-- These pins supply the program and hash only. Both transactions use the Claim builder.
theorem exampleClaim : comparison .exampleCancel := ofMatched _ (by native_decide)
theorem referenceClaim : comparison .referenceCancel := ofMatched _ (by native_decide)

end Formal.Universal.Properties.UP012.Tests.ClaimWidth
