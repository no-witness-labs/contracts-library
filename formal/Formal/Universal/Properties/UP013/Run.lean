import Formal.Universal.Properties.UP013.WitnessSearch
import Formal.Universal.Properties.SpendingSearch
import Formal.Universal.Workflow.Declarative.Types
import Formal.Universal.TxModels.TimedProfiles

namespace Formal.Universal.Properties.UP013

open Formal.Universal.Workflow.Declarative

private def rangeClaim : Goal :=
  ⟨``statement, #["validScriptContext", "(accepts {fuel})", "(rejects {fuel})"]⟩

private def rangeSupport : Goal :=
  ⟨``applicability, #["validScriptContext", "(accepts {fuel})"]⟩

private def component (profile : TxModels.TxM024.Profile) : Component := {
  name := profile.name, statement := rangeClaim, applicability := some rangeSupport
  contextArgument := some ("." ++ profile.name)
  appliesTo := TxModels.TxM024.appliesTo profile
  skipReason := TxModels.TxM024.skipReason profile }

/-- Each admitted profile of the merged model gets its own range claim and applicability witness. -/
def run : PropertyRun := {
  models := #[{ id := "TxM-024", limitations := #[
    "The broad profile binds the script input and continuations to the target hash. It permits an optional ADA input, an optional asset, one or two balanced outputs and independent signatories.",
    "The two pinned vesting programs also admit Claim and Cancel with a symbolic script credential, one signer and one vested asset. Claim has two outputs and Cancel has one.",
    "Vesting retains the original open-ended intervals. Other programs may also use an exclusive finite upper bound after the start. A surviving model-valid replacement falsifies the claim, including for protocols that legitimately permit an unbounded range."] }]
  statement := rangeClaim
  applicability := some rangeSupport
  components := fun _ => TxModels.TxM024.rangeProfiles.map component
  theoremPrefix := "unboundedRange"
  proofTactic := "verifyUP013"
  witnessTags := fun target =>
    if TxModels.TxM018.admitsVesting target then #[]
    else Workflow.Preparation.Compatibility.SimpleRecord.acceptanceHints SpendingSearch.maxRecordFields target
  proofFor := fun target job =>
    if job.component == some "timed" && job.txModelId == some "TxM-024" &&
        !TxModels.TxM018.admitsVesting target then
      some ⟨"Formal.Universal.Properties.UP013.TimedRange", "verifyTimedRange"⟩
    else if job.role == .property && job.component == some "shared" &&
        job.txModelId == some "TxM-024" && TxModels.TxM018.admitsVesting target then
      some ⟨"Formal.Universal.Properties.UP013.VestingRange.Verify", "verifyVestingRange"⟩
    else none
  applicabilityFirst := fun _ => true
  fuel := 1000000
  scope := "Replace only the validity range with (-infinity, +infinity). " ++
    "Require explicit rejection within 1,000,000 CEK steps whenever the original is model-valid and accepted and the changed context is model-valid. " ++
    "Applicability requires a witness to all three premises. Fuel exhaustion cannot witness explicit rejection." }

end Formal.Universal.Properties.UP013
