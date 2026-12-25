import Formal.Universal.Properties.UP012.Definition
import Formal.Universal.Properties.UP012.WitnessSearch
import Formal.Universal.TxModels.TimedProfiles
import Formal.Universal.Workflow.Declarative.Types

namespace Formal.Universal.Properties.UP012

open Formal.Universal.Workflow.Declarative (Component Goal PropertyRun)
open TxModels.TxM024 (Profile signerProfiles appliesTo skipReason)

private def claim : Goal :=
  ⟨``statement, #["validScriptContext", "(accepts {fuel})", "(rejects {fuel})"]⟩

private def support : Goal :=
  ⟨``applicability, #["validScriptContext", "(accepts {fuel})"]⟩

private def component (part : Profile) : Component := {
  name := part.name
  statement := claim
  applicability := some support
  contextArgument := some ("." ++ part.name)
  appliesTo := appliesTo part
  skipReason := skipReason part }

/-- Each profile must establish its own original acceptance and mutation guards. -/
def run : PropertyRun := {
  models := #[{ id := "TxM-024", limitations := #[
    "Claim and Cancel each admit either pinned vesting program. The keyDatum profile requires compatible declared spending inputs.",
    "These three profiles have a sole signer and symbolic script credential. Owner, recipient and signer are independent in keyDatum.",
    "The two pinned vesting programs retain the open-ended shared family. Other programs use the timed family, which also permits a later exclusive validity end.",
    "Both broad profiles bind the target hash and permit arbitrary signer lists. The first key can be unrelated to the action's required approvals.",
    "The rule concerns position zero. A valid accepted removal refutes the rule even when the required approvals remain present."] }]
  statement := claim
  applicability := some support
  components := fun _ => signerProfiles.map component
  applicabilityFirst := fun _ => true
  proofTactic := "verifyUP012"
  witnessTags := fun target =>
    if TxModels.TxM018.admitsVesting target then #[]
    else Workflow.Preparation.Compatibility.SimpleRecord.hints target
  theoremPrefix := "dropSigner"
  fuel := 1000000
  scope := "Remove the first signer in the selected model; preserve validScriptContext premises. " ++
    "Require explicit rejection within 1,000,000 CEK steps. Applicability is checked separately. " ++
    "This does not establish correct-owner authorization or arbitrary transaction coverage." }

end Formal.Universal.Properties.UP012
