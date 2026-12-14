import Formal.Universal.Properties.UP014.Definition
import Formal.Universal.Properties.ContinuationRun

namespace Formal.Universal.Properties.UP014

open Workflow.Declarative (PropertyRun)
open ContinuationRun (goal components)

def run : PropertyRun := {
  models := #[{ id := "TxM-021", limitations := #[
    "This pairing covers the declared action families of the pinned spending programs.",
    "Claim retains the symbolic script credential of TxM-007. Wider Claim and Rotate bind the script hash and permit two independently staked continuations.",
    "The redirect changes the address and removes the datum of every payment-matched output. Only the first matching output undergoes the inline datum change.",
    "The replacement always uses two credentials, an empty asset list and three integers, including on Rotate."] }]
  statement := goal ``statement
  applicability := some (goal ``applicability)
  components := fun _ => components ``statement ``applicability
  applicabilityFirst := fun _ => true
  proofFor := fun _ _ => some ⟨"Formal.Universal.Properties.UP014.Verify", "verifyUP014"⟩
  theoremPrefix := "continuationOtherDatum"
  fuel := 1000000
  scope := "Require explicit rejection after replacing only the first continuation's inline datum. " ++
    "Check baseline validity and acceptance, redirect rejection, the original Option.any difference guard and changed validity together. " ++
    "Fuel exhaustion does not establish rejection within 1,000,000 CEK steps." }

end Formal.Universal.Properties.UP014
