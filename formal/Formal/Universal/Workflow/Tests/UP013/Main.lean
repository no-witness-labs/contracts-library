import Formal.Universal.Workflow.App.Run
import Formal.Universal.Workflow.Tests.VacuityControl
import Formal.Universal.Workflow.Tests.UP013.ApplicabilityControl
import Formal.Universal.Workflow.Tests.UP013.NegativeControl

namespace Formal.Universal.Workflow.Tests.UP013

open Lean Formal.Universal.Workflow Formal.Universal.Workflow.Tests.Support

private def runApp (blueprint selector : String) : IO App.RunRecord := do
  let catalogue ← Fixture.catalogue
  let leanPath := (← IO.getEnv "LEAN_PATH").getD ""
  check "UP013 app scenarios receive a prepared Lean search path" (!leanPath.trim.isEmpty)
  check "native UP013 catalogue registers a single range model"
    (catalogue.checks == Fixture.selection)
  let run ← App.Run.runWith Fixture.selection (fun id => pure (catalogue.loadCheck id))
    { path := blueprint, validators := #[selector], timeoutMs := 300000 }
    { executorOptions := { leanPath }, outputRoot := "output" }
  IO.print run.text
  check "UP013 app completes without orchestration errors" (run.finished && run.exitCode == 0)
  check "UP013 saved app index matches the returned run"
    ((← IO.ofExcept (Json.parse (← IO.FS.readFile (run.directory / "run.json")))) == run.toJson)
  check "UP013 app retains the exact shared input snapshot"
    ((← IO.FS.readFile (run.directory / "input.json")) == (← IO.FS.readFile blueprint))
  check "UP013 app retains the requested target and combinations"
    (run.validators.size == 1 && run.validators[0]!.name == selector &&
     run.validators[0]!.checks.map (·.id) == Fixture.selection)
  return run

private def resultDirectory (result : Assessor.CheckResult) : IO System.FilePath := do
  let some input := result.evidence.find? (·.fileName == some "input.json")
    | throw (IO.userError "UP013: missing retained check input")
  let some directory := input.parent | throw (IO.userError "UP013: missing check directory")
  check "saved UP013 assessment matches the returned result"
    ((← IO.ofExcept (Json.parse (← IO.FS.readFile (directory / "check-result.json")))) == result.toJson)
  for reference in result.evidence do
    check "UP013 assessment evidence exists" (← reference.pathExists)
  return directory

private def vesting (blueprint : String) : IO System.FilePath := do
  startCase s!"UP013: vesting range components on {blueprint}"
    "Claim and Cancel PASS with separate applicability; broad claim shares their deadline"
    "Catalogue.loadCheck -> App.Run.runWith -> Engine.verifyOne" 300000
  let run ← runApp blueprint Fixture.selector
  let #[selected] := run.validators[0]!.checks | throw (IO.userError "expected one UP013 pairing")
  let some result := selected.result | throw (IO.userError "missing UP013 result")
  let configured ← IO.ofExcept ((← Fixture.catalogue).loadCheck Fixture.merged)
  let directory ← resultDirectory result
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile (directory / "execution.json")))
  let jobs ← IO.ofExcept (manifest.getObjVal? "jobs" >>= Json.getArr?)
  IO.println s!"CheckResult: {directory / "check-result.json"}"
  showCompilerLogs directory
  check "one vesting pairing retains six bound observations under one deadline"
    (result.notRun.isNone && result.skippedComponents.isEmpty &&
     result.check.propertyDefinition == configured.context.propertyDefinition &&
     result.check.binding == configured.context.binding &&
     result.check.propertyDefinition.id? == some "UP-013" &&
     result.check.propertyDefinition.version? == some 1 &&
     result.check.propertyDefinition.primary? == some "Formal.Universal.Properties.UP013.statement" &&
     (manifest.getObjValAs? Nat "budgetMs").toOption == some 300000 &&
     (manifest.getObjVal? "propertyDefinition").toOption == some configured.context.propertyDefinition.toJson &&
     jobs.size == 6 && result.obligations.size == 6 &&
     (← IO.FS.readFile (directory / "input.json")) == (← IO.FS.readFile blueprint))
  let mut moduleNames := #["Generated.Types", "Generated.Tx"]
  for part in #["claim", "cancel", "shared"] do
    let #[main, support] := result.obligations.filter (·.job.component == some part)
      | throw (IO.userError s!"missing {part} property or applicability")
    let name := s!"unboundedRange_spend_{part}"
    let applies := { moduleName := s!"Generated.Applicability_{part}", name := name ++ "_applies" : JobRef }
    moduleNames := moduleNames ++ #[applies.moduleName, s!"Generated.Checks_{part}"]
    check s!"{part} uses the registered statement, its complete model projection and its own support"
      (main.job.name == name && main.job.moduleName == s!"Generated.Checks_{part}" &&
       main.job.role == .property && main.job.applicability == some applies &&
       support.job.moduleName == applies.moduleName && support.job.name == applies.name &&
       support.job.role == .applicability && support.job.applicability.isNone &&
       main.job.statement == s!"Formal.Universal.Properties.UP013.statement validScriptContext (accepts 1000000) (rejects 1000000) (spend .{part})" &&
       support.job.statement == s!"Formal.Universal.Properties.UP013.applicability validScriptContext (accepts 1000000) (spend .{part})")
    check s!"{part} retains its own accepted and model-valid witness"
      (support.observed == some .valid && support.status == .pass && support.evidenceComplete)
    if part == "shared" && result.timedOut then
      check "a timed-out broad claim remains unresolved and the pairing displays TIMEOUT"
        (main.observed == some .inconclusive && main.status == .inconclusive && !main.evidenceComplete &&
         result.status == .inconclusive && selected.displayStatus == "TIMEOUT")
    else
      check s!"{part} has a supported completed PASS"
        (main.observed == some .valid && main.status == .pass && main.evidenceComplete)
    for row in #[main, support] do
      let #[record] := jobs.filter (fun record =>
        (record.getObjValAs? String "name").toOption == some row.job.name)
        | throw (IO.userError s!"missing or duplicated observation for {row.job.name}")
      let link := row.job.applicability.map (fun ref => Json.mkObj [
        ("module", .str ref.moduleName), ("name", .str ref.name)]) |>.getD .null
      check "the saved observation matches its qualified row, source and binding"
        (row.job.propertyId == "UP-013" && row.job.txModelId == some Fixture.merged.modelId &&
         row.job.binding == some configured.context.binding && row.job.expected == .valid &&
         (record.getObjVal? "component").toOption == some (.str part) &&
         (record.getObjVal? "module").toOption == some (.str row.job.moduleName) &&
         (record.getObjVal? "role").toOption == some (.str row.job.role.label) &&
         (record.getObjVal? "statement").toOption == some (.str row.job.statement) &&
         (record.getObjVal? "observed").toOption == some (.str (if row.evidenceComplete then "valid" else "inconclusive")) &&
         (record.getObjVal? "evidenceComplete").toOption == some (.bool row.evidenceComplete) &&
         (record.getObjVal? "applicability").toOption == some link &&
         (record.getObjVal? "combinedCheck").toOption == some configured.context.binding.combinedCheck.toJson &&
         (record.getObjVal? "transactionModel").toOption == some configured.context.binding.txModel.toJson)
  let broad := if result.timedOut then "TIMEOUT" else "PASS"
  check "the app retains both pinned PASS verdicts alongside the broad verdict"
    (selected.componentVerdicts == #[("claim", "PASS"), ("cancel", "PASS"), ("shared", broad)] &&
     selected.displayStatus == (if result.timedOut then "TIMEOUT" else "PASS"))
  let modules ← IO.ofExcept (manifest.getObjVal? "modules" >>= Json.getArr?)
  check "each vesting component executes in order with support before the linked claim"
    ((← modules.mapM (stringField · "name")) == moduleNames)
  for name in moduleNames do
    let source := directory / (name.replace "." "/" ++ ".lean")
    check s!"UP013 retains {name} source and both compiler streams"
      ((← source.pathExists) && (← (source.withExtension "stdout.log").pathExists) &&
       (← (source.withExtension "stderr.log").pathExists))
  check "UP013 app publishes the shared source index" (run.sourceIndex == some "sources/index.json")
  let index ← IO.ofExcept (Json.parse (← IO.FS.readFile (run.directory / "sources/index.json")))
  let sources ← IO.ofExcept do (← index.getObjVal? "sources").getArr?
  let modules ← sources.mapM fun source => stringField source "module"
  check "UP013 shared project snapshots are unique" (modules.toList.eraseDups.length == modules.size)
  for name in #[Fixture.model.moduleName,
      "Formal.Universal.Properties.UP013.Definition", "Formal.Universal.Properties.UP013.Run"] do
    check s!"UP013 source index retains {name} exactly once" ((modules.filter (· == name)).size == 1)
  for source in sources do
    let name ← stringField source "module"
    let snapshot := run.directory / (← stringField source "source")
    check "UP013 shared source snapshots compile successfully and retain their compiled files"
      ((← stringField source "state") == "compiled" &&
       (← (run.directory / (← stringField source "compiled")).pathExists))
    check "UP013 source snapshots match the project sources used by the run"
      ((← IO.FS.readFile snapshot) == (← IO.FS.readFile (name.replace "." "/" ++ ".lean")))
  return run.directory

private def unsupported (blueprint selector : String) :
    IO System.FilePath := do
  startCase "UP013: mint-only target"
    "one SKIPPED pairing; no obligations, generated modules, or solver execution"
    "Catalogue.loadCheck -> App.Run.runWith -> model admission" 300000
  let run ← runApp blueprint selector
  let catalogue ← Fixture.catalogue
  for selected in run.validators[0]!.checks do
    let some result := selected.result | throw (IO.userError "UP013: missing skipped result")
    let configured ← IO.ofExcept (catalogue.loadCheck selected.id)
    let directory ← resultDirectory result
    check "UP013 non-execution retains the exact reason without a passing observation"
      (result.status == .inconclusive && result.notRun == some .unsupported &&
       selected.notRunReason == some .unsupported && selected.displayStatus == "SKIPPED" &&
       result.obligations.isEmpty && !result.reasons.isEmpty && !result.timedOut)
    check "UP013 non-execution retains the selected official property and model binding"
      (result.check.propertyDefinition == configured.context.propertyDefinition &&
       result.check.binding == configured.context.binding)
    check "UP013 non-execution retains input without creating execution artifacts"
      ((← IO.FS.readFile (directory / "input.json")) == (← IO.FS.readFile blueprint) &&
       !(← (directory / "execution.json").pathExists) &&
       !(← (directory / "Generated").pathExists) &&
       !result.evidence.any (fun path => path.toString.endsWith ".lean"))
  check "UP013 non-execution creates no shared source bundle"
    (run.sourceIndex.isNone && !(← (run.directory / "sources").pathExists))
  return run.directory

def run : IO Unit := do
  ApplicabilityControl.unit
  NegativeControl.unit
  let reference ← vesting Fixture.blueprint
  let panel ← vesting "Formal/Universal/Workflow/Tests/Projects/linear-vesting/plutus.json"
  let skipped ← unsupported "Formal/Universal/Workflow/Tests/Unit/Input/Fixtures/blueprint.json" "other.beta"
  check "UP013 reference, frozen panel and unsupported target have separate run evidence"
    ([reference, panel, skipped].eraseDups.length == 3)
  NegativeControl.run
  IO.println "UP013 whole-workflow checks passed."

/-- Regenerate the historic shared declaration or the merged shared component
    using the model identity in the recorded run. -/
def checkSharedVacuity (root : System.FilePath) : IO Unit := do
  let index ← IO.ofExcept (Json.parse (← IO.FS.readFile (root / "run.json")))
  let validators ← IO.ofExcept (index.getObjValAs? (Array Json) "validators")
  let #[target] := validators.filter (fun v =>
      (v.getObjValAs? String "name").toOption == some VacuityControl.selector)
    | throw (IO.userError "expected one never_accept validator in the retained run index")
  let checks ← IO.ofExcept (target.getObjValAs? (Array Json) "checks")
  let supported := #["TxM-016", Fixture.merged.modelId]
  let rows := checks.filter fun row =>
    let prop := row.getObjVal? "property"
    (prop >>= (·.getObjValAs? String "id")).toOption == some "UP-013" &&
    (prop >>= (·.getObjValAs? Nat "definition_version")).toOption == some 1 &&
    (row.getObjValAs? String "tx_model").toOption.any supported.contains
  let #[row] := rows | throw (IO.userError
    s!"expected one shared UP-013 v1 check (TxM-016 or {Fixture.merged.modelId}); found {rows.size}")
  let id ← stringField row "tx_model"
  let expected := s!"validators/{VacuityControl.selector}/UP-013-v1-{id}/check-result.json"
  check "the index selects a completed shared-model check at its recorded path"
    ((row.getObjValAs? String "result").toOption == some expected &&
     (row.getObjVal? "error").toOption == some .null &&
     (row.getObjValAs? Bool "timed_out").toOption == some false &&
     (row.getObjVal? "not_run").toOption == some .null)
  if id == Fixture.merged.modelId then
    VacuityControl.checkRun "UP-013" Fixture.property root Fixture.model
  else
    let historical := { Fixture.property.run with
      models := #[{ id := "TxM-016" }], components := fun _ => #[] }
    VacuityControl.checkRun "UP-013" { Fixture.property with run := historical } root

end Formal.Universal.Workflow.Tests.UP013

open Formal.Universal.Workflow.Tests in
def main (args : List String) : IO Unit := do
  match args with
  | [] => UP013.run
  | ["--unit"] =>
    UP013.ApplicabilityControl.unit
    UP013.NegativeControl.unit
  | ["--check-shared-vacuity", dir] =>
    UP013.checkSharedVacuity dir
  | _ => throw (IO.userError "Usage: workflow_up013_tests [--unit|--check-shared-vacuity RUN_DIR]")
