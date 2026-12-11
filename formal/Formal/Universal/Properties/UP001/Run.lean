import Formal.Universal.Properties.UP001.PurposeSearch
import Formal.Universal.Workflow.Declarative.Types

namespace Formal.Universal.Properties.UP001

open Formal.Universal.Workflow Formal.Universal.Workflow.Declarative

private def purposes : Array Purpose := #[.spend, .mint, .withdraw, .publish, .vote, .propose]

private def purposeChecks : Array Component := purposes.map fun purpose => {
  name := purpose.name
  statement := ⟨``statement, #["(accepts {fuel})"]⟩
  contextArgument := some ("." ++ purpose.name)
  skipReason := fun target =>
    if target.declaredPurposes.contains purpose then
      some s!"The declared {purpose.name} handler excludes {purpose.name} from UP-001."
    else none }

/-- One shared model checks nonacceptance for every undeclared V3 script purpose. -/
def run : PropertyRun := {
  models := #[{ id := "TxM-017", limitations := #[
    "Checks each undeclared purpose over arbitrary transaction information, raw redeemers and its purpose-specific payload.",
    "A counterexample may not correspond to a ledger-valid transaction."] }]
  statement := ⟨``statement, #["(accepts {fuel})"]⟩
  components := fun _ => purposeChecks
  proofTactic := "verifyUP001"
  theoremPrefix := "otherPurpose"
  fuel := 5000000
  scope := "No acceptance within 5,000,000 CEK steps for each undeclared purpose. " ++
    "Fuel exhaustion satisfies the claim; it does not establish explicit rejection." }

end Formal.Universal.Properties.UP001
