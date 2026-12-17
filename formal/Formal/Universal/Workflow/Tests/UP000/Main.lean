import Formal.Universal.Workflow.App.Run
import Formal.Universal.Workflow.Tests.UP000.NegativeControl

namespace Formal.Universal.Workflow.Tests.UP000

open Lean Formal.Universal.Workflow Formal.Universal.Workflow.Tests.Support

private def runApp (blueprint selector : String) : IO App.RunRecord := do
  let catalogue ← Fixture.catalogue
  let leanPath := (← IO.getEnv "LEAN_PATH").getD ""
  check "UP000 app scenarios receive a prepared Lean search path" (!leanPath.trim.isEmpty)
  check "native UP000 catalogue supplies one shared model" (catalogue.checks == Fixture.selection)
  let run ← App.Run.runWith Fixture.selection (fun id => pure (catalogue.loadCheck id))
    { path := blueprint, validators := #[selector], timeoutMs := 300000 }
    { executorOptions := { leanPath }, outputRoot := "output" }
  IO.print run.text
  check "UP000 app completes without orchestration errors" (run.finished && run.exitCode == 0)
  check "UP000 saved app index matches the returned run"
    ((← IO.ofExcept (Json.parse (← IO.FS.readFile (run.directory / "run.json")))) == run.toJson)
  check "UP000 app retains the exact shared input snapshot"
    ((← IO.FS.readFile (run.directory / "input.json")) == (← IO.FS.readFile blueprint))
  check "UP000 app retains the named validator and selected model"
    (run.validators.size == 1 && run.validators[0]!.name == selector &&
     run.validators[0]!.checks.map (·.id) == Fixture.selection)
  return run

private def resultDirectory (result : Assessor.CheckResult) : IO System.FilePath := do
  let some input := result.evidence.find? (·.fileName == some "input.json")
    | throw (IO.userError "UP000: missing retained check input")
  let some directory := input.parent | throw (IO.userError "UP000: missing check directory")
  check "saved UP000 assessment matches the returned result"
    ((← IO.ofExcept (Json.parse (← IO.FS.readFile (directory / "check-result.json")))) == result.toJson)
  for reference in result.evidence do
    check "UP000 assessment evidence exists" (← reference.pathExists)
  return directory

private def checkSources (run : App.RunRecord) : IO Unit := do
  check "UP000 publishes the shared source index" (run.sourceIndex == some "sources/index.json")
  let index ← IO.ofExcept (Json.parse (← IO.FS.readFile (run.directory / "sources/index.json")))
  let sources ← IO.ofExcept do (← index.getObjVal? "sources").getArr?
  let modules ← sources.mapM fun source => stringField source "module"
  check "UP000 shared project snapshots are unique" (modules.toList.eraseDups.length == modules.size)
  for name in #[Fixture.model.moduleName, "Formal.Universal.Properties.UP000.Definition",
      "Formal.Universal.Properties.UP000.WitnessSearch", "Formal.Universal.Properties.UP000.Run"] do
    check s!"UP000 source index retains {name}" (modules.contains name)
  for source in sources do
    let name ← stringField source "module"
    let snapshot := run.directory / (← stringField source "source")
    check "UP000 retains the compiled shared source"
      ((← stringField source "state") == "compiled" &&
       (← (run.directory / (← stringField source "compiled")).pathExists))
    check "UP000 shared source snapshots match the project files"
      ((← IO.FS.readFile snapshot) == (← IO.FS.readFile (name.replace "." "/" ++ ".lean")))

private def checkObservation (manifest : Json) (observation : Executor.ObservedResult) : IO Unit := do
  let #[job] ← IO.ofExcept (manifest.getObjVal? "jobs" >>= Json.getArr?)
    | throw (IO.userError "UP000: expected one observation in the retained manifest")
  check "the saved observation belongs to the registered theorem"
    ((← stringField job "module") == "Generated.Checks" && (← stringField job "name") == "someAccepted_spend" &&
     (← stringField job "property") == "UP-000" && (← stringField job "txModelId") == Fixture.id.modelId &&
     (← stringField job "role") == "property" && (← stringField job "statement") == Fixture.expectedStatement &&
     (job.getObjValAs? Bool "evidenceComplete").toOption == some true &&
     (job.getObjValAs? (Array String) "issues").toOption == some #[])
  let messages ← (← IO.ofExcept (job.getObjVal? "diagnostics" >>= Json.getArr?)).mapM fun diagnostic =>
    stringField diagnostic "message"
  let prefixText := "UP-000 TxM-016 verified native witness "
  let witnesses := messages.filter (·.startsWith prefixText)
  if observation == .valid then
    let #[message] := witnesses | throw (IO.userError "UP000: expected one native witness in the positive fixture")
    let some index := (message.drop prefixText.length).toNat?
      | throw (IO.userError "UP000: witness index must be a natural number")
    check "the positive observation identifies a real candidate"
      ((← stringField job "observed") == "valid" && index < Formal.Universal.TxModels.TxM016.candidates.length)
  else
    check "the falsified existential contains no native witness"
      ((← stringField job "observed") == "falsified" && witnesses.isEmpty)

private def executed (blueprint selector : String) (status : Assessor.Status)
    (observation : Executor.ObservedResult) : IO Unit := do
  startCase s!"UP000: {selector} acceptance existence" s!"one {status.label} check on TxM-016"
    "Catalogue.loadCheck -> App.Run.runWith -> Engine.verifyOne" 300000
  let run ← runApp blueprint selector
  let some result := run.validators[0]!.checks[0]!.result | throw (IO.userError "UP000: missing result")
  let directory ← resultDirectory result
  IO.println s!"CheckResult: {directory / "check-result.json"}"
  showCompilerLogs directory
  let configured ← IO.ofExcept ((← Fixture.catalogue).loadCheck Fixture.id)
  check "UP000 retains the registered property, model, and limitations"
    (result.check.propertyDefinition == configured.context.propertyDefinition &&
     result.check.binding == configured.context.binding)
  let #[row] := result.obligations | throw (IO.userError "UP000: expected one property obligation")
  check "UP000 records the expected compiled result at the registered bound"
    (result.status == status && result.notRun.isNone && !result.timedOut &&
     row.status == status && row.observed == some observation && row.evidenceComplete &&
     row.job.name == "someAccepted_spend" && row.job.statement == Fixture.expectedStatement &&
     row.job.expected == .valid &&
     row.job.role == .property && row.job.applicability.isNone &&
     row.job.propertyId == "UP-000" && row.job.txModelId == some Fixture.id.modelId &&
     row.job.binding == some configured.context.binding)
  check "UP000 check retains the exact captured input"
    ((← IO.FS.readFile (directory / "input.json")) == (← IO.FS.readFile blueprint))
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile (directory / "execution.json")))
  checkObservation manifest observation
  let modules ← IO.ofExcept do (← manifest.getObjVal? "modules").getArr?
  check "UP000 executes three generated modules in the allotted time"
    (modules.size == 3 && (manifest.getObjValAs? Nat "budgetMs").toOption == some 300000)
  for name in #["Types", "Tx", "Checks"] do
    let source := directory / "Generated" / s!"{name}.lean"
    check s!"UP000 retains generated {name} source and compiler logs"
      ((← source.pathExists) && (← (source.withExtension "stdout.log").pathExists) &&
       (← (source.withExtension "stderr.log").pathExists))
  checkSources run

private def unsupported : IO Unit := do
  let blueprint := "Formal/Universal/Workflow/Tests/Unit/Input/Fixtures/blueprint.json"
  let run ← runApp blueprint "other.beta"
  let selected := run.validators[0]!.checks[0]!
  let some result := selected.result | throw (IO.userError "UP000: missing skipped result")
  let directory ← resultDirectory result
  check "a mint-only validator is skipped with no solver verdict"
    (result.status == .inconclusive && result.notRun == some .unsupported &&
     selected.notRunReason == some .unsupported && selected.displayStatus == "SKIPPED" &&
     result.obligations.isEmpty && !result.reasons.isEmpty && !result.timedOut)
  let configured ← IO.ofExcept ((← Fixture.catalogue).loadCheck Fixture.id)
  check "UP000 retains the binding and input for unsupported targets"
    (result.check.propertyDefinition == configured.context.propertyDefinition &&
     result.check.binding == configured.context.binding &&
     (← IO.FS.readFile (directory / "input.json")) == (← IO.FS.readFile blueprint))
  check "an unsupported target has no generated source or execution"
    (!(← (directory / "execution.json").pathExists) && !(← (directory / "Generated").pathExists) &&
     run.sourceIndex.isNone && !(← (run.directory / "sources").pathExists))

def run : IO Unit := do
  NegativeControl.unit
  executed Fixture.blueprint Fixture.selector .pass .valid
  executed NegativeControl.blueprint NegativeControl.selector .fail .falsified
  unsupported
  IO.println "UP000 whole-workflow checks passed."

end Formal.Universal.Workflow.Tests.UP000

def main (args : List String) : IO Unit := do
  if args == ["--unit"] then Formal.Universal.Workflow.Tests.UP000.NegativeControl.unit
  else if args.isEmpty then Formal.Universal.Workflow.Tests.UP000.run
  else throw (IO.userError "Usage: workflow_up000_tests [--unit]")
