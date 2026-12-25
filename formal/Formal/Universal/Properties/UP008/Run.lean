import Formal.Universal.Properties.UP008.Definition
import Formal.Universal.Properties.ContinuationRun

namespace Formal.Universal.Properties.UP008

open Workflow.Declarative (PropertyRun)
open ContinuationRun (goal sharedComponents)

def run : PropertyRun := {
  models := #[{ id := "TxM-022", limitations := #[
    "Pinned spending programs retain all TxM-021 action profiles. Other admitted programs use one shared TxM-016 spending family.",
    "Shared spending binds the program hash and varies the datum, redeemer and signers with one or two balanced outputs. It gives a program-level result without identifying named actions.",
    "Claim retains the symbolic script credential of TxM-007. Wider Claim and Rotate bind the script hash and permit two independently staked continuations.",
    "The redirect changes the address and removes the datum of every payment-matched output. Only the first match receives one unit of the fixed asset.",
    "The new input funds the asset and lovelace. A new key output returns the lovelace. The amount varies independently of the fixed asset quantity."] }]
  statement := goal ``statement
  applicability := some (goal ``applicability)
  components := fun _ => sharedComponents ``statement ``applicability
  applicabilityFirst := fun _ => true
  witnessTags := ContinuationRun.witnessTags
  declarationHeartbeats := ContinuationRun.transitionHeartbeats
  proofFor := fun _ job =>
    if job.component == some "shared" then
      some ⟨"Formal.Universal.Properties.UP008.SharedVerify", "verifySharedJunk"⟩
    else some ⟨"Formal.Universal.Properties.UP008.Verify", "verifyUP008"⟩
  theoremPrefix := "junkToken"
  fuel := 1000000
  scope := "Require explicit rejection after adding one unit of zzzzjunk/zzzzjunk to the first continuation. " ++
    "Check baseline validity and acceptance, redirect rejection and changed validity together. " ++
    "Fuel exhaustion does not establish rejection within 1,000,000 CEK steps." }

end Formal.Universal.Properties.UP008
