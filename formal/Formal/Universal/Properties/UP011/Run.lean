import Formal.Universal.Properties.UP011.Definition
import Formal.Universal.Properties.ContinuationRun

namespace Formal.Universal.Properties.UP011

open Workflow.Declarative (PropertyRun)
open ContinuationRun (goal sharedComponents)

def run : PropertyRun := {
  models := #[{ id := "TxM-022", limitations := #[
    "Pinned spending programs retain all TxM-021 action profiles. Other admitted programs use one shared TxM-016 spending family.",
    "Shared spending binds the program hash and varies the datum, redeemer and signers with one or two balanced outputs. It gives a program-level result without identifying named actions.",
    "Claim retains the symbolic script credential of TxM-007. Wider Claim and Rotate bind the script hash and permit two independently staked continuations.",
    "The redirect changes the address and removes the datum of every payment-matched output. Only the first matching output undergoes the payment credential change.",
    "The payment change leaves the staking credential and datum intact. Another payment match can remain."] }]
  statement := goal ``statement
  applicability := some (goal ``applicability)
  components := fun _ => sharedComponents ``statement ``applicability
  applicabilityFirst := fun _ => true
  witnessTags := ContinuationRun.witnessTags
  declarationHeartbeats := ContinuationRun.transitionHeartbeats
  proofFor := fun _ job =>
    if job.component == some "shared" then
      some ⟨"Formal.Universal.Properties.UP011.SharedVerify", "verifySharedPayment"⟩
    else some ⟨"Formal.Universal.Properties.UP011.Verify", "verifyUP011"⟩
  theoremPrefix := "continuationElsewhere"
  fuel := 1000000
  scope := "Require explicit rejection after replacing only the first continuation's payment credential. " ++
    "Check baseline validity and acceptance, redirect rejection, the original Option.any difference guard and changed validity together. " ++
    "Fuel exhaustion does not establish rejection within 1,000,000 CEK steps." }

end Formal.Universal.Properties.UP011
