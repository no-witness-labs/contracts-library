import Formal.Universal.Properties.UP007.Definition
import Formal.Universal.TxModels.ContinuationProfiles
import Formal.Universal.Workflow.Declarative.Types

namespace Formal.Universal.Properties.UP007

open Workflow.Declarative (PropertyRun Component Goal)
open TxModels.TxM021 (Profile profiles)

private def goal (name : Lean.Name) : Goal :=
  ⟨name, #["validScriptContext", "(accepts {fuel})", "(rejects {fuel})"]⟩

private def component (part : Profile) : Component := {
  name := part.name
  statement := goal ``statement
  applicability := some (goal ``applicability)
  optionalBranch := true
  contextArgument := some ("." ++ part.name)
  appliesTo := fun target => (TxModels.TxM019.actions target).contains part.action }

/-- A proved empty guard excludes just that profile. Every applicable profile
    must have its own witness before the implication can count as a PASS. -/
def run : PropertyRun := {
  models := #[{ id := "TxM-021", limitations := #[
    "This pairing covers the declared action families of the pinned spending programs.",
    "Claim retains the symbolic script credential of TxM-007. Wider Claim and Rotate bind the script hash and permit two independently staked continuations.",
    "The redirect changes the address and removes the datum of every payment-matched output. Only the first matching output undergoes the staking change.",
    "A rejected redirect alone establishes no separate reliance on staking credentials."] }]
  statement := goal ``statement
  applicability := some (goal ``applicability)
  components := fun _ => profiles.map component
  applicabilityFirst := fun _ => true
  proofFor := fun _ _ => some ⟨"Formal.Universal.Properties.UP007.Verify", "verifyUP007"⟩
  theoremPrefix := "continuationStake"
  fuel := 1000000
  scope := "Require explicit rejection after replacing only the first continuation's staking credential. " ++
    "Check baseline validity and acceptance, redirect rejection, the original Option.any difference guard and changed validity together. " ++
    "Fuel exhaustion does not establish rejection within 1,000,000 CEK steps." }

end Formal.Universal.Properties.UP007
