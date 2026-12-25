import Formal.Universal.TxModels.Definitions.TxM022
import Formal.Universal.Workflow.Preparation.Compatibility
import Formal.Universal.Workflow.Declarative.Catalogue
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Tests.Support

namespace Formal.Universal.Properties.Tests.ContinuationSelection

open Formal.Universal.Workflow Formal.Universal.Workflow.Declarative Formal.Universal.Workflow.Tests.Support

private def contains (source fragment : String) : Bool := (source.splitOn fragment).length > 1

private def checkProfiles (configured : Generator.ConfiguredCheck) (id : CheckId)
    (theoremPrefix : String) (sharedTactic : String)
    (target : TargetDescription) (profiles : Array String) (schedule : Bool := false) : IO Unit := do
  let code := id.propertyId.replace "-" ""
  let family := s!"Formal.Universal.Properties.{code}"
  let model := id.modelId.replace "-" ""
  let statement := family ++ ".statement"
  let applicability := family ++ ".applicability"
  let plan ← IO.ofExcept ((Generator.generateOne configured target "Generated").mapError toString)
  let expected := profiles.flatMap fun profile =>
    #[s!"Generated.Applicability_{profile}", s!"Generated.Checks_{profile}"]
  check s!"{target.name} generates only eligible profiles, each applicability before its claim"
    (plan.modules.map (·.name) == #["Generated.Types", "Generated.Tx"] ++ expected &&
     plan.jobs.size == profiles.size * 2 && plan.skippedComponents.isEmpty &&
     plan.propertyDefinition == some configured.context.propertyDefinition &&
     plan.jobs.all fun job => job.propertyId == id.propertyId && job.txModelId == some id.modelId &&
       job.binding == some configured.context.binding && job.expected == .valid)
  let hash ← IO.ofExcept (Preparation.Program.scriptHashHex target.compiledCode)
  check "the selected program supplies both the evaluator and the model hash"
    (plan.modules.any (fun m => m.name == "Generated.Types" && contains m.source (reprStr target.compiledCode) &&
       contains m.source s!"def scriptHashHex : String := {reprStr hash}") &&
     plan.modules.any (fun m => m.name == "Generated.Tx" &&
       contains m.source s!"abbrev context := Formal.Universal.TxModels.{model}.context targetScriptHash"))
  for profile in profiles do
    let #[main, support] := plan.jobs.filter (·.component == some profile)
      | throw (IO.userError s!"expected one check and one support for {profile}")
    let name := s!"{theoremPrefix}_context_{profile}"
    let arg := if profile != "shared" then s!"(.pinned .{profile})" else s!".{profile}"
    let args := s!"validScriptContext (accepts 1000000) (rejects 1000000) (context {arg})"
    check s!"{profile} retains the guarded statement and independent support at the registered bound"
      (main.name == name && support.name == name ++ "_applies" &&
       main.role == .property && support.role == .applicability &&
       main.optionalBranch && !support.optionalBranch && main.branchGroup.isNone &&
       main.moduleName == s!"Generated.Checks_{profile}" &&
       support.moduleName == s!"Generated.Applicability_{profile}" &&
       main.applicability == some ⟨support.moduleName, support.name⟩ && support.applicability.isNone &&
       main.statement == s!"{statement} {args}" && support.statement == s!"{applicability} {args}")
    let (proofModule, tactic) := if profile == "shared" then
      ("SharedVerify", sharedTactic) else ("Verify", s!"verify{code}")
    let inputs := if schedule then #[7, 4, 0, 2, 2, 2, 0]
      else if profile == "shared" then Preparation.Compatibility.SimpleRecord.hints target else #[]
    let arguments := inputs.foldl (fun text tag => text ++ " " ++ toString tag) ""
    for (job, defn) in [(main, statement), (support, applicability)] do
      check s!"{job.name} verifies the selected proposition"
        (plan.modules.any fun m => m.name == job.moduleName &&
          (contains m.source "set_option maxHeartbeats 8000000 in" == schedule) &&
          contains m.source s!"import {family}.{proofModule}\n" &&
          contains m.source s!"theorem {job.name} :\n    {job.statement} := by\n  unfold {defn}\n  {tactic}{arguments}\n")

/-- Every continuation check keeps one binding and two exclusive routes. -/
def run (property : Property) (propertyId theoremPrefix : String)
    (sharedTactic : String) : IO Unit := do
  let modelId := "TxM-022"
  let model : Model := ⟨"Formal.Universal.TxModels.Definitions.TxM022", TxModels.TxM022.runnable⟩
  let catalogue ← IO.ofExcept (← Catalogue.load #[property] #[model])
  let id : CheckId := ⟨propertyId, 1, modelId⟩
  check "one v1 registration preserves the bound and excludes other model IDs"
    (catalogue.checks == #[id] && property.run.fuel == 1000000 &&
     #["TxM-007", "TxM-016", "TxM-021"].all fun other =>
       (catalogue.loadCheck {id with modelId := other}).toOption.isNone)
  let configured ← IO.ofExcept (catalogue.loadCheck id)
  let profilesFor := checkProfiles configured id theoremPrefix sharedTactic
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
  let mint := {spend with name := "mint", purpose := some .mint}
  let parameter : ArgumentDescription := {schema := .null, title := none, description := none}
  let reject := fun (other : TargetDescription) (kind : Generator.ErrorKind) => do
    match Generator.generateOne configured other "Generated.Unsupported" with
    | .error e => check s!"{propertyId} rejects an ineligible or malformed target" (e.kind == kind)
    | .ok _ => throw (IO.userError s!"{propertyId} admitted an unsupported target")
  for other in [{target with plutusVersion := "v2"}, {target with handlers := #[]},
      {target with handlers := #[mint]}, {target with parameters := some #[parameter]}] do
    reject other .unsupported
  let unpinned ← IO.ofExcept ((← Input.read "Formal/Universal/Workflow/Tests/UP012/Inputs/reusable.json"
    "never_accept.never_accept").mapError toString)
  for other in [unpinned.target, {unpinned.target with name := target.name},
      {target with handlers := target.handlers.push mint}] do
    profilesFor other #["shared"]
  let int := Lean.Json.mkObj [("dataType", .str "integer")]
  let bytes := Lean.Json.mkObj [("dataType", .str "bytes")]
  let ctor := fun (tag : Nat) fields =>
    ({schema := Lean.Json.mkObj [("dataType", .str "constructor"), ("index", Lean.toJson tag),
       ("fields", .arr fields)], title := none, description := none} : ArgumentDescription)
  let shaped := fun fields => {unpinned.target with
    handlers := unpinned.target.handlers.map fun h => {h with
      datum := some (ctor 7 fields), redeemer := some (ctor 0 #[])}}
  checkProfiles configured id theoremPrefix sharedTactic (shaped #[bytes, int, int, int]) #["shared"] true
  profilesFor (shaped #[bytes, bytes, bytes, int]) #["shared"]
  -- A malformed program may clear the V3 spending gate, but cannot produce an evaluator.
  reject {target with compiledCode := target.compiledCode ++ "00"} .invalidPlan

end Formal.Universal.Properties.Tests.ContinuationSelection
