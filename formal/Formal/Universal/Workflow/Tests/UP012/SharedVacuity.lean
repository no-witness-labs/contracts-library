import Formal.Universal.Properties.UP012.Run
import Formal.Universal.TxModels.Definitions.TxM016
import Formal.Universal.Workflow.Assessor
import Formal.Universal.Workflow.Declarative.Generator
import Formal.Universal.Workflow.Executor.Diagnostics
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Tests.Support

namespace Formal.Universal.Workflow.Tests.UP012.SharedVacuity

open Lean Formal.Universal.Workflow Formal.Universal.Workflow.Tests.Support

private def selector := "never_accept.never_accept"
private def fixture := "Formal/Universal/Workflow/Tests/UP012/Inputs/reusable.json"

private def planFor (blueprint : System.FilePath) : IO GenerationPlan := do
  let t := (← IO.ofExcept ((← Input.read blueprint selector).mapError toString)).target
  let hash ← IO.ofExcept (Preparation.Program.scriptHashHex t.compiledCode)
  check "shared vacuity control pins the frozen never_accept V3 program"
    (hash == "eaef4b02e2a6b394858ca3d4c69e47123e9e1ecb0ea69a050069aacf" &&
     t.plutusVersion == "v3" && t.declaredPurposes == #[.spend])
  let p : Declarative.Property := {
    run := Formal.Universal.Properties.UP012.run
    runModule := "Formal.Universal.Properties.UP012.Run"
    definitionModule := "Formal.Universal.Properties.UP012.Definition"
    metadataPath := "Formal/Universal/Properties/UP012/metadata.json" }
  let m : Declarative.Model := {
    moduleName := "Formal.Universal.TxModels.Definitions.TxM016"
    runnable := Formal.Universal.TxModels.TxM016.runnable }
  IO.ofExcept ((Declarative.generate "UP-012" p m t "Generated").mapError toString)

def unit : IO Unit := do
  let plan ← planFor fixture
  let #[claim, support] := plan.jobs | throw (IO.userError "expected two never_accept obligations")
  check "shared never_accept control links the original universal to its own applicability"
    (claim.name == "dropSigner_spend" && support.name == "dropSigner_spend_applies" &&
     claim.role == .property && support.role == .applicability &&
     claim.applicability == some ⟨support.moduleName, support.name⟩ && support.applicability.isNone &&
     claim.statement == "Formal.Universal.Properties.UP012.statement validScriptContext (accepts 1000000) (rejects 1000000) spend" &&
     support.statement == "Formal.Universal.Properties.UP012.applicability validScriptContext (accepts 1000000) spend" &&
     plan.jobs.all fun j => j.expected == .valid && j.txModelId == some "TxM-016")

/-- Re-assess the declaration-scoped Lean output from a completed installed workflow run. -/
def checkRun (root : System.FilePath) : IO Unit := do
  let root ← IO.FS.realPath root
  let dir := root / "validators" / selector / "UP-012-v1-TxM-016"
  let plan ← planFor (dir / "input.json")
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "execution.json")))
  let saved ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "check-result.json")))
  check "shared rejecting control completed both jobs inside the recorded budget"
    ((manifest.getObjValAs? String "state").toOption == some "completed" &&
     (manifest.getObjValAs? Nat "budgetMs").toOption == some 300000 &&
     (manifest.getObjValAs? String "target").toOption == some selector &&
     (manifest.getObjVal? "problems").toOption == some (.arr #[]) &&
     (manifest.getObjVal? "retention_errors").toOption == some (.arr #[]))
  for m in plan.modules do
    let path := dir / ((m.name.replace "." "/") ++ ".lean")
    check s!"captured {m.name} matches the real program, model and generated goals"
      ((← IO.FS.readFile path) == m.source)
  let some module := plan.modules.find? (·.name == "Generated.Checks")
    | throw (IO.userError "missing shared control proof module")
  let path := dir / "Generated/Checks.lean"
  let modules ← IO.ofExcept (manifest.getObjVal? "modules" >>= Json.getArr?)
  let some entry := modules.find? (fun m => (m.getObjValAs? String "name").toOption == some module.name)
    | throw (IO.userError "missing scoped module execution")
  let capturedPath := System.FilePath.mk (← stringField entry "path")
  check "the checks module finished with its deliberate Falsified observation"
    ((entry.getObjValAs? Nat "exitCode").toOption == some 1 &&
     (entry.getObjValAs? Bool "timedOut").toOption == some false)
  let (jobs, problems) := Executor.Diagnostics.observe module capturedPath plan.jobs {
    state := .finished, exitCode := some 1,
    stdout := ← IO.FS.readFile (path.withExtension "stdout.log")
    stderr := ← IO.FS.readFile (path.withExtension "stderr.log") }
  let a := Assessor.assessPlan plan { state := .completed, jobs, problems }
  let #[claim, support] := a.rows | throw (IO.userError "missing scoped vacuity evidence")
  check "never_accept has a valid conditional, falsified applicability, and an inconclusive result"
    (problems.isEmpty && jobs.all (fun j => j.issues.isEmpty && j.evidenceComplete) &&
     claim.observed == some .valid && support.observed == some .falsified &&
     a.status == .inconclusive && a.rows.all (·.status == .inconclusive) &&
     (saved.getObjValAs? String "status").toOption == some a.status.label)
  let raw ← IO.ofExcept (manifest.getObjVal? "jobs" >>= Json.getArr?)
  let assessed ← IO.ofExcept (saved.getObjVal? "obligations" >>= Json.getArr?)
  check "neither retained report loses or duplicates a vacuity obligation"
    (raw.size == 2 && assessed.size == 2)
  for ((job, expected), (record, row)) in
      (plan.jobs.zip #["valid", "falsified"]).zip (raw.zip assessed) do
    for item in #[record, row] do
      check s!"{job.name}: retained job matches scoped evidence"
        ((← stringField item "name") == job.name && (← stringField item "module") == job.moduleName &&
         (← stringField item "role") == job.role.label && (← stringField item "statement") == job.statement &&
         (← stringField item "observed") == expected && (item.getObjValAs? Bool "evidenceComplete").toOption == some true)
    check s!"{job.name}: shared-model scope and inconclusive row retained"
      ((← stringField record "txModelId") == "TxM-016" && (← stringField record "property") == "UP-012" &&
       (← stringField row "status") == "INCONCLUSIVE")
  IO.println "Shared never_accept readback passed: valid conditional, falsified applicability, inconclusive check."

end Formal.Universal.Workflow.Tests.UP012.SharedVacuity
