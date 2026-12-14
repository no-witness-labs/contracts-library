import Formal.Universal.Properties.UP008.Definition
import Formal.Universal.Properties.ContinuationRun

namespace Formal.Universal.Properties.UP008

open Workflow.Declarative (PropertyRun)
open ContinuationRun (goal components)

def run : PropertyRun := {
  models := #[{ id := "TxM-021", limitations := #[
    "This pairing covers the declared action families of the pinned spending programs.",
    "Claim retains the symbolic script credential of TxM-007. Wider Claim and Rotate bind the script hash and permit two independently staked continuations.",
    "The redirect changes the address and removes the datum of every payment-matched output. Only the first match receives one unit of the fixed asset.",
    "The new input funds the asset and lovelace. A new key output returns the lovelace. The amount varies independently of the fixed asset quantity."] }]
  statement := goal ``statement
  applicability := some (goal ``applicability)
  components := fun _ => components ``statement ``applicability
  applicabilityFirst := fun _ => true
  proofFor := fun _ _ => some ⟨"Formal.Universal.Properties.UP008.Verify", "verifyUP008"⟩
  theoremPrefix := "junkToken"
  fuel := 1000000
  scope := "Require explicit rejection after adding one unit of zzzzjunk/zzzzjunk to the first continuation. " ++
    "Check baseline validity and acceptance, redirect rejection and changed validity together. " ++
    "Fuel exhaustion does not establish rejection within 1,000,000 CEK steps." }

end Formal.Universal.Properties.UP008
