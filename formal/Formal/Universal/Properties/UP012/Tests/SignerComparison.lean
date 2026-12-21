import Formal.Universal.Properties.UP012.Tests.SignerWidth
import Formal.Universal.Properties.ContinuationCheck

namespace Formal.Universal.Properties.UP012.Tests.SignerWidth

open CardanoLedgerApi.V3 (ScriptContext validScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open TxModels.OutputAcceptance (Case)
open TxModels
open Support (ledgerFuel signatoriesOf)
open ContinuationCheck (accepts rejects bytes isUnit unitSound errors errorSound)

variable {α : Type} (base : α → ScriptContext) (sample : ByteString → α) (pin : Case)

/-- Support both signer counts independently. Rejecting one changed sample
    is separate from proving the universal rule over the original family. -/
def comparison : Prop :=
  let program := pin.target.1
  let accept := accepts program ledgerFuel
  let original := base (sample pin.target.2)
  applicability validScriptContext accept base ∧
  rejects program ledgerFuel (withoutFirstSigner original) ∧
  applicability validScriptContext accept (prefixed base) ∧
  ¬ statement validScriptContext accept (rejects program ledgerFuel) (optional base)

private def matched : Bool :=
  let (program, hash) := pin.target
  let p := sample hash
  let original := base p
  let extra := prefixed base (p, bytes 28 1)
  validScriptContext original &&
    validScriptContext (withoutFirstSigner original) &&
    errors program ledgerFuel (withoutFirstSigner original) &&
    isUnit (cekExecuteProgram program [toTerm original] ledgerFuel) &&
    validScriptContext extra &&
    isUnit (cekExecuteProgram program [toTerm extra] ledgerFuel)

private theorem ofMatched (width : Nat) (count : ∀ p, (signatoriesOf (base p)).length = width)
    (h : matched base sample pin = true) (positive : width ≠ 0 := by decide) :
    comparison base sample pin := by
  simp only [matched, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨valid, changed⟩, rejected⟩, accepted⟩, validExtra⟩, acceptedExtra⟩ := h
  let p := sample pin.target.2
  let q := (p, bytes 28 1)
  have signed : signatoriesOf (base p) ≠ [] := by
    intro empty
    have len := count p
    rw [empty] at len
    exact positive len.symm
  refine ⟨premises_apply _ _ _ p valid (unitSound _ accepted) signed changed,
    errorSound _ _ _ rejected,
    premises_apply _ _ _ q validExtra (unitSound _ acceptedExtra) (List.cons_ne_nil _ _) valid, ?_⟩
  intro all
  exact acceptedRemoval_refutes pin.target.1 ledgerFuel validScriptContext (prefixed base) q
    validExtra (unitSound _ acceptedExtra) (List.cons_ne_nil _ _) valid (unitSound _ accepted)
    ((statement_iff _ _ _ _).mp all).2

private def vault (hash : ByteString) : TxM009.SpendLeaves := {
  owner := bytes 28 3, signer := bytes 28 3, recipient := bytes 28 4
  script := hash, prevTx := bytes 32 10, txId := bytes 32 11
  inputAda := 5200000, fee := 200000, validFrom := 0 }

private def cancel (hash : ByteString) : TxM008.CancelLeaves := {
  beneficiary := bytes 28 3, locker := bytes 28 4, name := bytes 1 1
  total := 10, start := 0, finish := 100, recovery := 200
  script := hash, prevTx := bytes 32 10, txId := bytes 32 11
  scriptAda := 3000000, feeInputAda := 2000000
  fee := 200000, now := 250, signer := bytes 28 4 }

-- The pins select only a program and hash. The builder selects the action.
theorem vaultSpend : comparison TxM009.spend vault .vault :=
  ofMatched _ _ _ 1 (fun _ => rfl) (by native_decide)

theorem exampleClaim : comparison TxM007.claim ContinuationCheck.claim .exampleCancel :=
  ofMatched _ _ _ 1 (fun _ => rfl) (by native_decide)

theorem referenceClaim : comparison TxM007.claim ContinuationCheck.claim .referenceCancel :=
  ofMatched _ _ _ 1 (fun _ => rfl) (by native_decide)

theorem exampleCancel : comparison TxM008.cancel cancel .exampleCancel :=
  ofMatched _ _ _ 1 (fun _ => rfl) (by native_decide)

theorem referenceCancel : comparison TxM008.cancel cancel .referenceCancel :=
  ofMatched _ _ _ 1 (fun _ => rfl) (by native_decide)

/-- The three committee actions use the same program and hash. Only the
    supplied builder chooses the action, including its original approvals. -/
def quorumComparison (build : ByteString → α → ScriptContext) (point : α) : Prop :=
  let (program, hash) := Case.update.target
  let family := build hash
  statement validScriptContext (accepts program ledgerFuel) (rejects program ledgerFuel) family ∧
    comparison family (fun _ => point) .update

private theorem quorumOfError (build : ByteString → α → ScriptContext) (point : α)
    (width : Nat)
    (count : ∀ p, (signatoriesOf (build Case.update.target.2 p)).length = width)
    (control : matched (build Case.update.target.2) (fun _ => point) .update = true)
    (reject : ∀ p, errors Case.update.target.1 ledgerFuel
      (withoutFirstSigner (build Case.update.target.2 p)) = true)
    (positive : width ≠ 0 := by decide) : quorumComparison build point := by
  refine ⟨?_, ofMatched _ _ _ width count control positive⟩
  intro p _ _ _ _
  exact errorSound _ _ _ (reject p)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
/-- The original Update claim holds for every output list. -/
theorem update : quorumComparison (fun hash => OrderActions.spend hash .update)
    (OrderActions.orderWitness .update) :=
  quorumOfError _ _ 2 (fun _ => rfl) (by native_decide) (fun _ => rfl)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
/-- The original Ratify claim holds for every output list. -/
theorem ratify : quorumComparison (fun hash => OrderActions.spend hash .ratify)
    (OrderActions.orderWitness .ratify) :=
  quorumOfError _ _ 3 (fun _ => rfl) (by native_decide) (fun _ => rfl)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
/-- Rotate varies the successor, payout, continuation amount and payment order. -/
theorem rotate : quorumComparison TxM014.rotate
    ⟨bytes 28 3, bytes 28 6, bytes 28 5, bytes 28 8, 2500000, false⟩ :=
  quorumOfError _ _ 4 (fun _ => rfl) (by native_decide) (fun _ => rfl)

end Formal.Universal.Properties.UP012.Tests.SignerWidth
