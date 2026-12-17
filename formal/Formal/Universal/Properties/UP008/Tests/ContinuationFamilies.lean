import Formal.Universal.Properties.UP008.Definition
import Formal.Universal.Properties.Tests.ContinuationProfiles

namespace Formal.Universal.Properties.UP008.Tests.ContinuationFamilies

open CardanoLedgerApi.V3 (ScriptContext TxOutRef)
open PlutusCore.ByteString (ByteString)
open Formal.Universal.Support.Continuations
open Formal.Universal.Workflow (TargetDescription)
open Formal.Universal.TxModels
open TxM021 (Profile context)
open Formal.Universal.Properties.Tests.ContinuationProfiles

/-- The embedding preserves the entire changed transaction for every funding
    reference and amount, including the appended input and output. -/
theorem mutationExact (hash : ByteString) (a : TxM019.Action) (p : TxM019.Leaves a)
    (ref : TxOutRef) (amount : Int) :
    let before := TxM019.context hash a p
    let after := context hash (profile a) (embed a p)
    redirectContinuations after = redirectContinuations before ∧
    firstContinuation? after = firstContinuation? before ∧
    addJunkFrom after ref amount = addJunkFrom before ref amount := by
  dsimp only
  rw [contextExact]
  exact ⟨rfl, rfl, rfl⟩

variable (target : TargetDescription) (hash : ByteString)
    (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop)

/-- The union requires the same guarded universal on each enabled profile. -/
theorem propertyExact :
    statement valid accepts rejects (spend (target := target) hash) ↔
      ∀ part ∈ TxM021.profiles, Profile.action part ∈ TxM019.actions target →
        statement valid accepts rejects (context hash part) := by
  constructor
  · exact fun h part _ enabled p => h ⟨part, p, enabled⟩
  · exact fun h p => h p.part (profileCoverage p.part) p.enabled p.leaves

/-- Support is local to one profile. Preserve the transaction and its funding
    reference and amount, even when two profiles refer to the same action. -/
theorem applicabilityExact (part : Profile) :
    applicability valid accepts rejects
      (fun p : {p : Input target // p.part = part} => spend hash p.val) ↔
    part.action ∈ TxM019.actions target ∧
      applicability valid accepts rejects (context hash part) := by
  constructor
  · rintro ⟨⟨⟨_, p, enabled⟩, rfl⟩, ref, amount, guards⟩
    exact ⟨enabled, p, ref, amount, guards⟩
  · rintro ⟨enabled, p, ref, amount, guards⟩
    exact ⟨⟨⟨part, p, enabled⟩, rfl⟩, ref, amount, guards⟩

end Formal.Universal.Properties.UP008.Tests.ContinuationFamilies
