import Formal.Universal.Properties.UP011.Definition
import Formal.Universal.Properties.Tests.ContinuationProfiles

namespace Formal.Universal.Properties.UP011.Tests.ContinuationFamilies

open CardanoLedgerApi.V3 (ScriptContext Credential)
open PlutusCore.ByteString (ByteString)
open Formal.Universal.Workflow (TargetDescription)
open Formal.Universal.TxModels
open TxM021 (Profile context)
open Formal.Universal.Properties.Tests.ContinuationProfiles

def replacePayment (ctx : ScriptContext) (credential : Credential) :=
  changeContinuation ctx fun o =>
    { o with txOutAddress := { o.txOutAddress with addressCredential := credential } }

/-- Preserve the combined redirect and the separate payment change to the first match. -/
theorem mutationExact (hash : ByteString) (a : TxM019.Action) (p : TxM019.Leaves a)
    (credential : Credential) :
    let before := TxM019.context hash a p
    let after := context hash (profile a) (embed a p)
    redirectContinuations after = redirectContinuations before ∧
    firstContinuation? after = firstContinuation? before ∧
    replacePayment after credential = replacePayment before credential := by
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

/-- Support is local to one profile. Preserve the transaction and the replacement
    credential together, even when two profiles refer to the same action. -/
theorem applicabilityExact (part : Profile) :
    applicability valid accepts rejects
      (fun p : {p : Input target // p.part = part} => spend hash p.val) ↔
    part.action ∈ TxM019.actions target ∧
      applicability valid accepts rejects (context hash part) := by
  constructor
  · rintro ⟨⟨⟨_, p, enabled⟩, rfl⟩, credential, guards⟩
    exact ⟨enabled, p, credential, guards⟩
  · rintro ⟨enabled, p, credential, guards⟩
    exact ⟨⟨⟨part, p, enabled⟩, rfl⟩, credential, guards⟩

end Formal.Universal.Properties.UP011.Tests.ContinuationFamilies
