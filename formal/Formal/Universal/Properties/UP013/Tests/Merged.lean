import Formal.Universal.Properties.UP013.Definition
import Formal.Universal.TxModels.Definitions.TxM018

namespace Formal.Universal.Properties.UP013.Tests.Merged

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.ByteString (ByteString)
open Formal.Universal.TxModels
open Formal.Universal.Workflow (TargetDescription)

-- These equalities cover the entire original context, for every choice of leaves.
-- Applying withRange to either side therefore gives the identical changed context.
theorem shared_exact (hash : ByteString) (p : TxM016.Leaves) :
    TxM018.spend hash .shared p = TxM016.spend hash p := rfl

theorem claim_exact (hash : ByteString) (p : TxM007.ClaimLeaves) :
    TxM018.spend hash .claim p = TxM007.claim p := rfl

theorem cancel_exact (hash : ByteString) (p : TxM008.CancelLeaves) :
    TxM018.spend hash .cancel p = TxM008.cancel p := rfl

/-- Inputs once the target has passed the model's unparameterized V3 spending
    admission. Only the historical pinned targets enable the extra two profiles. -/
structure Input (target : TargetDescription) where
  profile : TxM018.Profile
  leaves : TxM018.Leaves profile
  enabled : match profile with
    | .shared => True
    | .claim | .cancel => TxM018.admitsVesting target = true

def context {target} (hash : ByteString) (p : Input target) : ScriptContext :=
  TxM018.spend hash p.profile p.leaves

variable (target : TargetDescription) (hash : ByteString)
    (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop)

/-- UP-013 on the admitted union is exactly the conjunction of its admitted
    component claims, including the two full historical symbolic-hash domains. -/
theorem propertyExact :
    statement valid accepts rejects (context (target := target) hash) ↔
      (statement valid accepts rejects (TxM016.spend hash) ∧
       (TxM018.admitsVesting target = true →
        statement valid accepts rejects TxM007.claim ∧
        statement valid accepts rejects TxM008.cancel)) := by
  constructor
  · intro h
    exact ⟨fun p => h ⟨.shared, p, True.intro⟩,
      fun eligible => ⟨fun p => h ⟨.claim, p, eligible⟩,
                        fun p => h ⟨.cancel, p, eligible⟩⟩⟩
  · rintro ⟨general, pinned⟩ ⟨profile, p, eligible⟩
    cases profile with
    | shared => exact general p
    | claim => exact (pinned eligible).1 p
    | cancel => exact (pinned eligible).2 p

/-- One admitted component can witness applicability of the union. The workflow
    retains separate witnesses for the stronger per-component qualified verdicts. -/
theorem applicabilityExact :
    applicability valid accepts (context (target := target) hash) ↔
      (applicability valid accepts (TxM016.spend hash) ∨
       (TxM018.admitsVesting target = true ∧
        (applicability valid accepts TxM007.claim ∨
         applicability valid accepts TxM008.cancel))) := by
  constructor
  · rintro ⟨⟨profile, p, eligible⟩, witness⟩
    cases profile with
    | shared => exact Or.inl ⟨p, witness⟩
    | claim => exact Or.inr ⟨eligible, Or.inl ⟨p, witness⟩⟩
    | cancel => exact Or.inr ⟨eligible, Or.inr ⟨p, witness⟩⟩
  · rintro (⟨p, witness⟩ | ⟨eligible, (⟨p, witness⟩ | ⟨p, witness⟩)⟩)
    · exact ⟨⟨.shared, p, True.intro⟩, witness⟩
    · exact ⟨⟨.claim, p, eligible⟩, witness⟩
    · exact ⟨⟨.cancel, p, eligible⟩, witness⟩

end Formal.Universal.Properties.UP013.Tests.Merged
