import Formal.Universal.Properties.UP007.Definition
import Formal.Universal.Properties.ContinuationRun

namespace Formal.Universal.Properties.UP007

open Workflow.Declarative (PropertyRun)
open ContinuationRun (goal sharedComponents)

/-- A search heuristic only. The proof independently checks both actions,
    arbitrary raw data and the complete compiled program. -/
def transitionLayout (tags : List Nat) : Bool :=
  match Workflow.Preparation.Compatibility.SimpleRecord.unpack tags with
  | some s => s.fields == [.bytes, .byteList, .integer] &&
      s.actions.contains 0 && s.actions.contains 1
  | none => false

def run : PropertyRun := {
  models := #[{ id := "TxM-022", limitations := #[
    "Pinned spending programs retain all TxM-021 action profiles. Other admitted programs use one shared TxM-016 spending family.",
    "Shared spending binds the program hash and varies the datum, redeemer and signers with one or two balanced outputs. It gives a program-level result without identifying named actions.",
    "Claim retains the symbolic script credential of TxM-007. Wider Claim and Rotate bind the script hash and permit two independently staked continuations.",
    "The redirect changes the address and removes the datum of every payment-matched output. Only the first matching output undergoes the staking change.",
    "A rejected redirect alone establishes no separate reliance on staking credentials."] }]
  statement := goal ``statement
  applicability := some (goal ``applicability)
  components := fun _ => sharedComponents ``statement ``applicability
  applicabilityFirst := fun _ => true
  witnessTags := ContinuationRun.witnessTags
  declarationHeartbeats := fun target job =>
    if job.role == .property && job.component == some "shared" &&
        transitionLayout (ContinuationRun.witnessTags target).toList then some 8000000
    else none
  proofFor := fun _ job =>
    if job.component == some "shared" then
      some ⟨"Formal.Universal.Properties.UP007.SharedVerify", "verifySharedStake"⟩
    else some ⟨"Formal.Universal.Properties.UP007.Verify", "verifyUP007"⟩
  theoremPrefix := "continuationStake"
  fuel := 1000000
  scope := "Require explicit rejection after replacing only the first continuation's staking credential. " ++
    "Check baseline validity and acceptance, redirect rejection, the original Option.any difference guard and changed validity together. " ++
    "Fuel exhaustion does not establish rejection within 1,000,000 CEK steps." }

end Formal.Universal.Properties.UP007
