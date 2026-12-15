import Formal.Universal.Properties.UP014.Definition
import Formal.Universal.Properties.Tests.ContinuationProfiles

namespace Formal.Universal.Properties.UP014.Tests.ContinuationFamilies

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open Formal.Universal.Support.Continuations
open Formal.Universal.Workflow (TargetDescription)
open Formal.Universal.TxModels
open TxM021 (Profile context)
open Formal.Universal.Properties.Tests.ContinuationProfiles

/-- Context equality preserves the operation for any datum. The registered
    quantifiers below still select only the empty-list vesting encoding. -/
theorem mutationExact (hash : ByteString) (a : TxM019.Action) (p : TxM019.Leaves a)
    (datum : Data) :
    let before := TxM019.context hash a p
    let after := context hash (profile a) (embed a p)
    redirectContinuations after = redirectContinuations before ∧
    firstContinuation? after = firstContinuation? before ∧
    replaceDatum after datum = replaceDatum before datum := by
  dsimp only
  rw [contextExact]
  exact ⟨rfl, rfl, rfl⟩

variable (target : TargetDescription) (hash : ByteString)
    (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop)

/-- The same two credentials and three times determine the replacement on
    the union and on each enabled profile, including Rotate. -/
theorem propertyExact :
    statement valid accepts rejects (spend (target := target) hash) ↔
      ∀ part ∈ TxM021.profiles, Profile.action part ∈ TxM019.actions target →
        statement valid accepts rejects (context hash part) := by
  constructor
  · exact fun h part _ enabled p c1 c2 s f r => h ⟨part, p, enabled⟩ c1 c2 s f r
  · exact fun h p c1 c2 s f r => h p.part (profileCoverage p.part) p.enabled p.leaves c1 c2 s f r

/-- The same transaction and all five fields witness the guards on this profile. -/
theorem applicabilityExact (part : Profile) :
    applicability valid accepts rejects
      (fun p : {p : Input target // p.part = part} => spend hash p.val) ↔
    part.action ∈ TxM019.actions target ∧
      applicability valid accepts rejects (context hash part) := by
  constructor
  · rintro ⟨⟨⟨_, p, enabled⟩, rfl⟩, c1, c2, s, f, r, guards⟩
    exact ⟨enabled, p, c1, c2, s, f, r, guards⟩
  · rintro ⟨enabled, p, c1, c2, s, f, r, guards⟩
    exact ⟨⟨⟨part, p, enabled⟩, rfl⟩, c1, c2, s, f, r, guards⟩

end Formal.Universal.Properties.UP014.Tests.ContinuationFamilies
