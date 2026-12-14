import Formal.Universal.Properties.UP013.WitnessSearch
import Formal.Universal.Workflow.Declarative.Types

namespace Formal.Universal.Properties.UP013

open Formal.Universal.Workflow.Declarative

private def rangeClaim : Goal :=
  ⟨``statement, #["validScriptContext", "(accepts {fuel})", "(rejects {fuel})"]⟩

private def rangeSupport : Goal :=
  ⟨``applicability, #["validScriptContext", "(accepts {fuel})"]⟩

private def component (profile : TxModels.TxM018.Profile) : Component :=
  let name := match profile with
    | .claim => "claim"
    | .cancel => "cancel"
    | .shared => "shared"
  { name, statement := rangeClaim, applicability := some rangeSupport
    contextArgument := some ("." ++ name)
    skipReason := fun target => match profile with
      | .shared => none
      | .claim | .cancel =>
        if TxModels.TxM018.admitsVesting target then none
        else some s!"The {name} profile requires a pinned linear-vesting program." }

/-- Each admitted profile of the merged model gets its own range claim and applicability witness. -/
def run : PropertyRun := {
  models := #[{ id := "TxM-018", limitations := #[
    "The shared profile binds the script input and continuations to the target hash. It permits an optional ADA input, an optional asset, one or two balanced outputs and independent signatories.",
    "The two pinned vesting programs also admit Claim and Cancel with a symbolic script credential, one signer and one vested asset. Claim has two outputs and Cancel has one.",
    "Baselines have a finite lower bound and no upper bound. A surviving model-valid replacement falsifies the claim, including for protocols that legitimately permit an unbounded range."] }]
  statement := rangeClaim
  applicability := some rangeSupport
  components := fun _ => #[component .claim, component .cancel, component .shared]
  theoremPrefix := "unboundedRange"
  proofTactic := "verifyUP013"
  proofFor := fun target job =>
    if job.role == .property && job.component == some "shared" &&
        job.txModelId == some "TxM-018" && TxModels.TxM018.admitsVesting target then
      some ⟨"Formal.Universal.Properties.UP013.VestingRange.Verify", "verifyVestingRange"⟩
    else none
  applicabilityFirst := fun _ => true
  fuel := 1000000
  scope := "Replace only the validity range with (-infinity, +infinity). " ++
    "Require explicit rejection within 1,000,000 CEK steps whenever the original is model-valid and accepted and the changed context is model-valid. " ++
    "Applicability requires a witness to all three premises. Fuel exhaustion cannot witness explicit rejection." }

end Formal.Universal.Properties.UP013
