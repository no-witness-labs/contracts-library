import Formal.Universal.Properties.UP000.Definition
import Formal.Universal.Properties.UP000.WitnessSearch
import Formal.Universal.Workflow.Declarative.Types

namespace Formal.Universal.Properties.UP000

open Formal.Universal.Workflow.Declarative

/-- One target-bound spending model supplies the bounded acceptance-existence check. -/
def run : PropertyRun := {
  models := #[{ id := "TxM-023", limitations := #[
    "One script input, an optional ADA fee input, an optional single asset and one or two balanced outputs. The actual spending script hash is fixed by the supplied program.",
    "The inclusive start can have no upper bound or a later exclusive end. The validity predicate filters every candidate.",
    "The signer list, inline datum and redeemer vary. The existence of an accepted transaction in this family establishes reachability for at least one spend. Separate witnesses are needed for individual actions."] }]
  statement := {
    definition := ``statement
    arguments := #["validScriptContext", "(accepts {fuel})"] }
  proofTactic := "verifyUP000"
  witnessTags := Workflow.Preparation.Compatibility.SimpleRecord.acceptanceHints SpendingSearch.maxRecordFields
  theoremPrefix := "someAccepted"
  fuel := 1000000
  scope := "Require one model-valid transaction which the compiled spending validator accepts within 1,000,000 CEK steps. " ++
    "Suggested witnesses are checked against the supplied program. The full model existential remains available. " ++
    "The result is scoped to the model and evaluator bound. Ledger reachability requires separate evidence." }

end Formal.Universal.Properties.UP000
