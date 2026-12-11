import Formal.Universal.Properties.UP013.WitnessSearch
import Formal.Universal.Workflow.Declarative.Types

namespace Formal.Universal.Properties.UP013

open Formal.Universal.Workflow.Declarative

/-- Compare the scoped Claim and Cancel models with the broader spending family. -/
def run : PropertyRun := {
  models := #[
    { id := "TxM-007", limitations := #[
      "Claim on the two pinned linear-vesting programs. There are two inputs, two outputs, one signer and one vested asset under fixed policyA. Symbolic values vary within this action shape.",
      "The baseline range has a finite lower bound and no upper bound. The script credential is symbolic."] },
    { id := "TxM-008", limitations := #[
      "Cancel on the two pinned linear-vesting programs. There are two inputs, one output, one signer and one vested asset under fixed policyA. Symbolic values vary within this action shape.",
      "The baseline range has a finite lower bound and no upper bound. The script credential is symbolic."] },
    { id := "TxM-016", limitations := #[
      "Hash-bound spending with a finite lower bound, one script input, an optional ADA input, and one or two balanced outputs. Datum, redeemer and signatories vary.",
      "A surviving model-valid range replacement falsifies this claim on a family containing that spend. Protocols may legitimately accept a fully unbounded interval."] }]
  statement := {
    definition := ``statement
    arguments := #["validScriptContext", "(accepts {fuel})", "(rejects {fuel})"] }
  applicability := some {
    definition := ``applicability
    arguments := #["validScriptContext", "(accepts {fuel})"] }
  theoremPrefix := "unboundedRange"
  proofTactic := "verifyUP013"
  applicabilityFirst := fun model => model.runnable.metadata.id == "TxM-016"
  fuel := 1000000
  scope := "Replace only the validity range with (-infinity, +infinity). " ++
    "Require explicit rejection within 1,000,000 CEK steps whenever the original is model-valid and accepted and the changed context is model-valid. " ++
    "Applicability requires a witness to all three premises. Fuel exhaustion cannot witness explicit rejection." }

end Formal.Universal.Properties.UP013
