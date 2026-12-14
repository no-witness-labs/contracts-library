import Formal.Universal.TxModels.Definitions.TxM021
import Formal.Universal.Workflow.Declarative.Catalogue
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Tests.Support

namespace Formal.Universal.Properties.Tests.ContinuationSelection

open Formal.Universal.Workflow Formal.Universal.Workflow.Declarative Formal.Universal.Workflow.Tests.Support

private def contains (source fragment : String) : Bool := (source.splitOn fragment).length > 1

private def checkProfiles (configured : Generator.ConfiguredCheck) (propertyId theoremPrefix : String)
    (target : TargetDescription) (profiles : Array String) : IO Unit := do
  let code := propertyId.replace "-" ""
  let family := s!"Formal.Universal.Properties.{code}"
  let statement := family ++ ".statement"
  let applicability := family ++ ".applicability"
  let plan ← IO.ofExcept ((Generator.generateOne configured target "Generated").mapError toString)
  let expected := profiles.flatMap fun profile =>
    #[s!"Generated.Applicability_{profile}", s!"Generated.Checks_{profile}"]
  check s!"{target.name} generates only eligible profiles, each applicability before its claim"
    (plan.modules.map (·.name) == #["Generated.Types", "Generated.Tx"] ++ expected &&
     plan.jobs.size == profiles.size * 2 && plan.skippedComponents.isEmpty &&
     plan.propertyDefinition == some configured.context.propertyDefinition &&
     plan.jobs.all fun job => job.propertyId == propertyId && job.txModelId == some "TxM-021" &&
       job.binding == some configured.context.binding && job.expected == .valid)
  check "the selected program supplies both the evaluator and the model hash"
    (plan.modules.any (fun m => m.name == "Generated.Types" && contains m.source (reprStr target.compiledCode)) &&
     plan.modules.any (fun m => m.name == "Generated.Tx" &&
       contains m.source "abbrev context := Formal.Universal.TxModels.TxM021.context targetScriptHash"))
  for profile in profiles do
    let #[main, support] := plan.jobs.filter (·.component == some profile)
      | throw (IO.userError s!"expected one check and one support for {profile}")
    let name := s!"{theoremPrefix}_context_{profile}"
    let args := s!"validScriptContext (accepts 1000000) (rejects 1000000) (context .{profile})"
    check s!"{profile} retains the guarded statement and independent support at the registered bound"
      (main.name == name && support.name == name ++ "_applies" &&
       main.role == .property && support.role == .applicability &&
       main.optionalBranch && !support.optionalBranch && main.branchGroup.isNone &&
       main.moduleName == s!"Generated.Checks_{profile}" &&
       support.moduleName == s!"Generated.Applicability_{profile}" &&
       main.applicability == some ⟨support.moduleName, support.name⟩ && support.applicability.isNone &&
       main.statement == s!"{statement} {args}" && support.statement == s!"{applicability} {args}")
    for (job, defn) in [(main, statement), (support, applicability)] do
      check s!"{job.name} verifies the selected proposition"
        (plan.modules.any fun m => m.name == job.moduleName &&
          contains m.source s!"import {family}.Verify" &&
          contains m.source s!"theorem {job.name} :\n    {job.statement} := by\n  unfold {defn}\n  verify{code}\n")

/-- Check the shared continuation model against each property's own formulas and proof method. -/
def run (property : Property) (propertyId theoremPrefix : String) : IO Unit := do
  let model : Model := ⟨"Formal.Universal.TxModels.Definitions.TxM021", TxModels.TxM021.runnable⟩
  let catalogue ← IO.ofExcept (← Catalogue.load #[property] #[model])
  let id : CheckId := ⟨propertyId, 1, "TxM-021"⟩
  check "one v1 registration preserves the bound and cannot silently substitute for TxM-007"
    (catalogue.checks == #[id] && property.run.fuel == 1000000 &&
     (catalogue.loadCheck {id with modelId := "TxM-007"}).toOption.isNone)
  let configured ← IO.ofExcept (catalogue.loadCheck id)
  let profilesFor := checkProfiles configured propertyId theoremPrefix
  let vesting := #["claim", "claimWide", "cancel"]
  let reference ← IO.ofExcept ((← Input.read "Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json"
    "linear_vesting.linear_vesting").mapError toString)
  profilesFor reference.target vesting
  for (project, profiles) in [("vault", #["spend"]), ("linear-vesting", vesting),
      ("distribution-receipt", #["indexed", "unordered"]),
      ("quorum-certificate", #["update", "ratify", "rotate"])] do
    let name := project.replace "-" "_"
    let input ← IO.ofExcept ((← Input.read s!"Formal/Universal/Workflow/Tests/Projects/{project}/plutus.json"
      s!"{name}.{name}").mapError toString)
    profilesFor input.target profiles
    profilesFor {input.target with name := "renamed.target"} profiles
  let target := reference.target
  let some spend := target.handlers.find? (·.purpose == some .spend)
    | throw (IO.userError "missing spend handler")
  let parameter : ArgumentDescription := {schema := .null, title := none, description := none}
  for other in [{target with compiledCode := target.compiledCode ++ "00"}, {target with plutusVersion := "v2"},
      {target with handlers := #[]}, {target with parameters := some #[parameter]},
      {target with handlers := target.handlers.push {spend with purpose := some .mint}}] do
    match Generator.generateOne configured other "Generated.Unsupported" with
    | .error e => check "continuation checks require an exact unparameterized spending pin" (e.kind == .unsupported)
    | .ok _ => throw (IO.userError s!"{propertyId} admitted an unsupported target")

end Formal.Universal.Properties.Tests.ContinuationSelection
