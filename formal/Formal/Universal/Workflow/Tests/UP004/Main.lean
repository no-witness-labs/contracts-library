import Formal.Universal.Workflow.App.Run
import Formal.Universal.Workflow.Tests.UP004.NegativeControl

namespace Formal.Universal.Workflow.Tests.UP004

open Lean Formal.Universal.Workflow Formal.Universal.Workflow.Tests.Support

private def runApp (blueprint selector : String) (timeoutMs := 300000)
    (sourcePreparationTimeoutMs : Option Nat := none) : IO App.RunRecord := do
  let catalogue ← Fixture.catalogue
  let leanPath := (← IO.getEnv "LEAN_PATH").getD ""
  check "UP004 app scenarios receive a prepared Lean search path" (!leanPath.trim.isEmpty)
  check "native UP004 catalogue supplies one shared model" (catalogue.checks == Fixture.selection)
  let run ← App.Run.runWith Fixture.selection (fun id => pure (catalogue.loadCheck id))
    { path := blueprint, validators := #[selector], timeoutMs }
    { executorOptions := { leanPath }, outputRoot := "output", sourcePreparationTimeoutMs }
  IO.print run.text
  check "UP004 app completes without orchestration errors" (run.finished && run.exitCode == 0)
  check "UP004 saved app index matches the returned run"
    ((← IO.ofExcept (Json.parse (← IO.FS.readFile (run.directory / "run.json")))) == run.toJson)
  check "UP004 app retains the exact shared input snapshot"
    ((← IO.FS.readFile (run.directory / "input.json")) == (← IO.FS.readFile blueprint))
  check "UP004 app retains the named validator and selected model"
    (run.validators.size == 1 && run.validators[0]!.name == selector &&
     run.validators[0]!.checks.map (·.id) == Fixture.selection)
  return run

private def resultDirectory (result : Assessor.CheckResult) : IO System.FilePath := do
  let some input := result.evidence.find? (·.fileName == some "input.json")
    | throw (IO.userError "UP004: missing retained check input")
  let some directory := input.parent | throw (IO.userError "UP004: missing check directory")
  check "saved UP004 assessment matches the returned result"
    ((← IO.ofExcept (Json.parse (← IO.FS.readFile (directory / "check-result.json")))) == result.toJson)
  for reference in result.evidence do
    check "UP004 assessment evidence exists" (← reference.pathExists)
  return directory

private def checkSources (run : App.RunRecord) : IO Unit := do
  check "UP004 publishes the shared source index" (run.sourceIndex == some "sources/index.json")
  let index ← IO.ofExcept (Json.parse (← IO.FS.readFile (run.directory / "sources/index.json")))
  let sources ← IO.ofExcept do (← index.getObjVal? "sources").getArr?
  let modules ← sources.mapM fun source => stringField source "module"
  check "UP004 shared project snapshots are unique" (modules.toList.eraseDups.length == modules.size)
  for name in #[Fixture.model.moduleName, "Formal.Universal.Properties.UP004.Definition",
      "Formal.Universal.Properties.UP004.WitnessSearch", "Formal.Universal.Properties.UP004.Run"] do
    check s!"UP004 source index retains {name}" (modules.contains name)
  for source in sources do
    let name ← stringField source "module"
    let snapshot := run.directory / (← stringField source "source")
    check "UP004 retains the compiled shared source"
      ((← stringField source "state") == "compiled" &&
       (← (run.directory / (← stringField source "compiled")).pathExists))
    check "UP004 shared source snapshots match the project files"
      ((← IO.FS.readFile snapshot) == (← IO.FS.readFile (name.replace "." "/" ++ ".lean")))

private def checkObservation (manifest : Json) (observation : Executor.ObservedResult) : IO Unit := do
  let #[job] ← IO.ofExcept (manifest.getObjVal? "jobs" >>= Json.getArr?)
    | throw (IO.userError "UP004: expected one observation in the retained manifest")
  check "the saved observation belongs to the registered theorem"
    ((← stringField job "module") == "Generated.Checks" && (← stringField job "name") == "someRejected_spend" &&
     (← stringField job "property") == "UP-004" && (← stringField job "txModelId") == Fixture.id.modelId &&
     (← stringField job "role") == "property" && (← stringField job "statement") == Fixture.expectedStatement &&
     (job.getObjValAs? Bool "evidenceComplete").toOption == some true &&
     (job.getObjValAs? (Array String) "issues").toOption == some #[])
  let messages ← (← IO.ofExcept (job.getObjVal? "diagnostics" >>= Json.getArr?)).mapM fun diagnostic =>
    stringField diagnostic "message"
  let native := messages.filter (·.startsWith "UP-004 TxM-023 verified native witness ")
  let paired := messages.filter (·.startsWith "UP-004 TxM-023 verified accepted baseline and same-action rejection ")
  let full := "UP-004 TxM-023 searching the full model"
  let uniform := "UP-004 TxM-023 proved unit on every spend for both upper-bound shapes"
  if observation == .valid then
    check "the reference vesting spend has a checked accepted Claim and its same-action rejection"
      ((← stringField job "observed") == "valid" &&
       native == #["UP-004 TxM-023 verified native witness 1"] &&
       paired == #["UP-004 TxM-023 verified accepted baseline and same-action rejection 1"] &&
       !messages.contains full && !messages.contains uniform)
  else
    check "the complete family was falsified on the permissive vault"
      ((← stringField job "observed") == "falsified" && native.isEmpty && paired.isEmpty &&
       messages.contains uniform && !messages.contains full && messages.contains "❌ Falsified")

private def executed (blueprint selector : String) (status : Assessor.Status)
    (observation : Executor.ObservedResult) : IO System.FilePath := do
  startCase s!"UP004: {selector} rejection existence" s!"one {status.label} check on TxM-023"
    "Catalogue.loadCheck -> App.Run.runWith -> Engine.verifyOne" 300000
  let run ← runApp blueprint selector
  let some result := run.validators[0]!.checks[0]!.result | throw (IO.userError "UP004: missing result")
  let directory ← resultDirectory result
  IO.println s!"CheckResult: {directory / "check-result.json"}"
  showCompilerLogs directory
  let configured ← IO.ofExcept ((← Fixture.catalogue).loadCheck Fixture.id)
  check "UP004 retains the registered property, model, and limitations"
    (result.check.propertyDefinition == configured.context.propertyDefinition &&
     result.check.binding == configured.context.binding)
  let #[row] := result.obligations | throw (IO.userError "UP004: expected one property obligation")
  check "UP004 records the expected compiled result at the registered bound"
    (result.status == status && result.notRun.isNone && !result.timedOut &&
     row.status == status && row.observed == some observation && row.evidenceComplete &&
     row.job.name == "someRejected_spend" && row.job.statement == Fixture.expectedStatement &&
     row.job.expected == .valid &&
     row.job.role == .property && row.job.applicability.isNone &&
     row.job.propertyId == "UP-004" && row.job.txModelId == some Fixture.id.modelId &&
     row.job.binding == some configured.context.binding)
  check "UP004 check retains the exact captured input"
    ((← IO.FS.readFile (directory / "input.json")) == (← IO.FS.readFile blueprint))
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile (directory / "execution.json")))
  check "UP004 execution completed with no engine or retention errors"
    ((← stringField manifest "state") == "completed" &&
     (manifest.getObjValAs? (Array String) "problems").toOption == some #[] &&
     (manifest.getObjValAs? (Array String) "retention_errors").toOption == some #[])
  checkObservation manifest observation
  let modules ← IO.ofExcept do (← manifest.getObjVal? "modules").getArr?
  check "UP004 executes three generated modules in the allotted time"
    (modules.size == 3 && (manifest.getObjValAs? Nat "budgetMs").toOption == some 300000)
  for name in #["Types", "Tx", "Checks"] do
    let source := directory / "Generated" / s!"{name}.lean"
    check s!"UP004 retains generated {name} source and compiler logs"
      ((← source.pathExists) && (← (source.withExtension "stdout.log").pathExists) &&
       (← (source.withExtension "stderr.log").pathExists))
  checkSources run
  return run.directory

private def unsupported : IO System.FilePath := do
  let blueprint := "Formal/Universal/Workflow/Tests/Unit/Input/Fixtures/blueprint.json"
  let run ← runApp blueprint "other.beta"
  let selected := run.validators[0]!.checks[0]!
  let some result := selected.result | throw (IO.userError "UP004: missing skipped result")
  let directory ← resultDirectory result
  check "a mint-only validator is skipped with no solver verdict"
    (result.status == .inconclusive && result.notRun == some .unsupported &&
     selected.notRunReason == some .unsupported && selected.displayStatus == "SKIPPED" &&
     result.obligations.isEmpty && !result.reasons.isEmpty && !result.timedOut)
  let configured ← IO.ofExcept ((← Fixture.catalogue).loadCheck Fixture.id)
  check "UP004 retains the binding and input for unsupported targets"
    (result.check.propertyDefinition == configured.context.propertyDefinition &&
     result.check.binding == configured.context.binding &&
     (← IO.FS.readFile (directory / "input.json")) == (← IO.FS.readFile blueprint))
  check "an unsupported target has no generated source or execution"
    (!(← (directory / "execution.json").pathExists) && !(← (directory / "Generated").pathExists) &&
     run.sourceIndex.isNone && !(← (run.directory / "sources").pathExists))
  return run.directory

private def timedOut : IO System.FilePath := do
  startCase "UP004: native checks exceed the execution deadline"
    "one TIMEOUT check with inconclusive rejection existence"
    "Catalogue.loadCheck -> App.Run.runWith -> execution deadline" 1
  let run ← runApp Fixture.blueprint Fixture.selector 1 (some 300000)
  check "UP004 source preparation has a separate budget from the execution timeout"
    ((run.options.getObjValAs? Nat "source_preparation_timeout_ms").toOption == some 300000 &&
     (run.options.getObjValAs? Nat "timeout_ms").toOption == some 1)
  checkSources run
  let catalogue ← Fixture.catalogue
  for selected in run.validators[0]!.checks do
    let some result := selected.result | throw (IO.userError "UP004: missing timed-out result")
    let configured ← IO.ofExcept (catalogue.loadCheck selected.id)
    let directory ← resultDirectory result
    IO.println s!"CheckResult: {directory / "check-result.json"}"
    showCompilerLogs directory
    check "UP004 timeout is unresolved, with no passing or skipped result"
      (result.status == .inconclusive && result.timedOut && result.notRun.isNone &&
       selected.timedOut && selected.notRunReason.isNone && selected.displayStatus == "TIMEOUT" &&
       !result.reasons.isEmpty && result.obligations.size == 1 &&
       result.obligations.all fun row => row.status == .inconclusive &&
        row.observed == some .inconclusive && !row.evidenceComplete &&
        row.job.expected == .valid && row.job.applicability.isNone)
    check "UP004 timeout retains the selected native definition and model binding"
      (result.check.propertyDefinition == configured.context.propertyDefinition &&
       result.check.binding == configured.context.binding &&
       result.obligations.all fun row => row.job.binding == some configured.context.binding)
    check "UP004 timeout retains its original input"
      ((← IO.FS.readFile (directory / "input.json")) == (← IO.FS.readFile Fixture.blueprint))
    let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile (directory / "execution.json")))
    check "UP004 execution manifest records the original deadline and timeout"
      ((manifest.getObjVal? "state").toOption == some (.str "timedOut") &&
       (manifest.getObjVal? "budgetMs").toOption == some (Lean.toJson (1 : Nat)))
    for name in #["Types", "Tx", "Checks"] do
      check s!"UP004 timeout retains generated {name} source"
        (← (directory / "Generated" / s!"{name}.lean").pathExists)
    let modules ← IO.ofExcept do (← manifest.getObjVal? "modules").getArr?
    check "UP004 timeout records the module interrupted by the deadline"
      (!modules.isEmpty && modules.any fun item =>
        (item.getObjVal? "timedOut").toOption == some (.bool true))
    for item in modules do
      let path := System.FilePath.mk (← stringField item "path")
      check "UP004 timeout retains logs for recorded module attempts"
        ((← (path.withExtension "stdout.log").pathExists) &&
         (← (path.withExtension "stderr.log").pathExists))
  return run.directory

def run : IO Unit := do
  NegativeControl.unit
  let passed ← executed Fixture.blueprint Fixture.selector .pass .valid
  let failed ← executed NegativeControl.blueprint NegativeControl.selector .fail .falsified
  let skipped ← unsupported
  let timeout ← timedOut
  check "UP004 executed, skipped and timed-out cases retain separate evidence"
    ([passed, failed, skipped, timeout].eraseDups.length == 4)
  IO.println "UP004 whole-workflow checks passed."

end Formal.Universal.Workflow.Tests.UP004

def main (args : List String) : IO Unit := do
  if args == ["--unit"] then Formal.Universal.Workflow.Tests.UP004.NegativeControl.unit
  else if args.isEmpty then Formal.Universal.Workflow.Tests.UP004.run
  else throw (IO.userError "Usage: workflow_up004_tests [--unit]")
