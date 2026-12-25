import Formal.Universal.Properties.UP007.Run
import Formal.Universal.Properties.UP007.Tests.ContinuationFamilies
import Formal.Universal.Properties.Tests.SharedProfiles

namespace Formal.Universal.Properties.UP007.Tests.SharedProfiles

open CardanoLedgerApi.V3 (ScriptContext StakingCredential)
open PlutusCore.ByteString (ByteString)
open Support.Continuations
open Workflow (TargetDescription)
open Workflow.Declarative (Model)
open TxModels.TxM022 (Profile context)
open Formal.Universal.Properties.Tests.SharedProfiles
export Formal.Universal.Properties.Tests.SharedProfiles (eligible covered source contextExact Input spend)

variable (target : TargetDescription) (hash : ByteString)

theorem selectedNames (model : Model) :
    ((run.components model).filter (fun c => c.appliesTo target)).map (·.name) = names target :=
  selected target ``statement ``applicability

theorem mutationExact {A : Type} (part : Profile A) (p : A) (sc : Option StakingCredential) :
    let before := source hash part p
    let after := context hash part p
    redirectContinuations after = redirectContinuations before ∧
    firstContinuation? after = firstContinuation? before ∧
    ContinuationFamilies.replaceStake after sc = ContinuationFamilies.replaceStake before sc := by
  dsimp only
  rw [contextExact]
  exact ⟨rfl, rfl, rfl⟩

variable (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop)

/-- On a given target, check the whole of each selected domain. -/
theorem propertyExact :
    statement valid accepts rejects (spend (t := target) hash) ↔
      ∀ (A : Type) (part : Profile A), eligible target part →
        statement valid accepts rejects (source hash part) := by
  simp only [statement, allInputs, spendInput]

/-- A profile's own leaves and replacement must witness all five premises. -/
theorem applicabilityExact {A : Type} (part : Profile A) :
    applicability valid accepts rejects
      (fun p : { _p : A // eligible target part } => context hash part p.val) ↔
    eligible target part ∧ applicability valid accepts rejects (source hash part) := by
  rw [contextExact]
  constructor
  · rintro ⟨⟨p, enabled⟩, witness⟩
    exact ⟨enabled, p, witness⟩
  · rintro ⟨enabled, p, witness⟩
    exact ⟨⟨p, enabled⟩, witness⟩

end Formal.Universal.Properties.UP007.Tests.SharedProfiles
