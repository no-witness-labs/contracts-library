import Formal.Universal.Properties.UP000.Definition
import Formal.Universal.TxModels.Definitions.TxM011
import Formal.Universal.TxModels.Definitions.TxM016
import Formal.Universal.Workflow.Tests.TxModels.SpendingShape

/-! Pointwise inclusion of all four previously registered UP-000 spending families.
The two legacy vesting families carried a symbolic script credential. Their
target-hash-consistent slice embeds. The vault families already bound that credential. -/

namespace Formal.Universal.Properties.UP000.Tests.SharedFamily

open CardanoLedgerApi.V3 (PubKeyHash ScriptContext)
open PlutusCore.ByteString (ByteString)
open Formal.Universal.TxModels

/-- Let the caller bind the spending credential and retain all remaining leaves. -/
def ofShape (s : SpendingShape.Shape) (signers : List PubKeyHash) : TxM016.Leaves := {
  prevTx := s.prevTx, txId := s.txId, datum := s.datum, redeemer := s.redeemer
  validFrom := s.validFrom, ownAda := s.ownAda, fee := s.fee
  asset := s.asset, feeInput := s.feeInput, outputs := s.outputs, signers }

/-- The target-bound model represents the entire supplied spending shape. -/
theorem ofShape_exact (s : SpendingShape.Shape) (signers : List PubKeyHash) :
    TxM016.spend s.script (ofShape s signers) = SpendingShape.context s signers := by
  cases s
  rfl

open Formal.Universal.Workflow.Tests.TxModels.SpendingShape (vestingClaim vestingCancel singlePayout)

theorem claim_exact (hash : ByteString) (p : TxM007.ClaimLeaves) (bound : p.script = hash) :
    TxM016.spend hash (ofShape (vestingClaim p) [p.signer]) = TxM007.claim p := by
  subst hash
  rfl

theorem cancel_exact (hash : ByteString) (p : TxM008.CancelLeaves) (bound : p.script = hash) :
    TxM016.spend hash (ofShape (vestingCancel p) [p.signer]) = TxM008.cancel p := by
  subst hash
  rfl

private def vaultShape (hash : ByteString) (p : TxM010.Leaves) : SpendingShape.Shape :=
  singlePayout {
    owner := p.owner, signer := p.signer, recipient := p.recipient, script := hash
    prevTx := p.prevTx, txId := p.txId, inputAda := p.inputAda, fee := p.fee, validFrom := p.validFrom }

theorem oneInput_exact (hash : ByteString) (p : TxM010.Leaves) :
    TxM016.spend hash (ofShape (vaultShape hash p) [p.signer]) = TxM010.boundSpend hash p := rfl

private def widerShape (hash : ByteString) (p : TxM011.Leaves) : SpendingShape.Shape :=
  { vaultShape hash p.base with feeInput := if p.addInput then some (p.base.signer, p.extraAda) else none }

theorem optionalInput_exact (hash : ByteString) (p : TxM011.Leaves) :
    TxM016.spend hash (ofShape (widerShape hash p) [p.base.signer]) = TxM011.widerSpend hash p := by
  cases p with
  | mk base addInput extra => cases addInput <;> rfl

/-- Any UP-000 witness in an embedded family remains a witness with the same validity
    and evaluator predicates. The embedding need not be surjective. -/
theorem witnessPreserved {A : Type} (hash : ByteString) (source : A → ScriptContext)
    (embed : A → TxM016.Leaves) (same : ∀ p, TxM016.spend hash (embed p) = source p)
    (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop) :
    statement valid accepts source → statement valid accepts (TxM016.spend hash) := by
  rintro ⟨p, validAt, acceptsAt⟩
  refine ⟨embed p, ?_⟩
  rw [same p]
  exact ⟨validAt, acceptsAt⟩

end Formal.Universal.Properties.UP000.Tests.SharedFamily
