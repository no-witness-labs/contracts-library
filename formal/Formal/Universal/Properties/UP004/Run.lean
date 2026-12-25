import Formal.Universal.Properties.UP004.Definition
import Formal.Universal.Properties.UP004.WitnessSearch
import Formal.Universal.Workflow.Declarative.Types
import Formal.Universal.Workflow.Preparation.Compatibility

namespace Formal.Universal.Properties.UP004

open Formal.Universal.Workflow.Declarative

/-- One explicit rejection within the shared target-bound spending family. -/
def run : PropertyRun := {
  models := #[{ id := "TxM-023", limitations := #[
    "One script input, an optional ADA fee input, one optional asset and one or two balanced outputs. The spending script hash comes from the supplied program.",
    "The inclusive validity start can have no upper bound or a later exclusive end. The ledger validity check excludes one-millisecond intervals.",
    "Datum, redeemer and signers vary. Rejection may result from input encoding or transaction shape. Separate action replays check matched accepted baselines and explicit rejections."] }]
  statement := { definition := ``statement, arguments := #["validScriptContext", "(rejects {fuel})"] }
  theoremPrefix := "someRejected"
  proofTactic := "verifyUP004"
  witnessTags := fun target =>
    -- Distinguish a record description from a bare list of action tags.
    let record := Workflow.Preparation.Compatibility.SimpleRecord.hints target
    if !record.isEmpty then #[1] ++ record else
    let tags := Workflow.Preparation.Compatibility.fieldlessSpendTags target
    if tags.size > 1 then #[0] ++ tags else #[]
  fuel := 1000000
  scope := "Require one model-valid spend with an explicit error or non-unit halt within 1,000,000 CEK steps. " ++
    "A completed FAIL requires falsification over the full model. Fuel exhaustion cannot witness rejection." }

end Formal.Universal.Properties.UP004
