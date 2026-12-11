import Formal.Universal.TxModels.Definitions.TxM016
import Formal.Universal.Workflow.Assessor
import Formal.Universal.Workflow.Declarative.Generator
import Formal.Universal.Workflow.Executor.Diagnostics
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Tests.Support

namespace Formal.Universal.Workflow.Tests.VacuityControl

open Lean Formal.Universal.Workflow Formal.Universal.Workflow.Tests.Support

def selector := "never_accept.never_accept"
def fixture := "Formal/Universal/Workflow/Tests/UP012/Inputs/reusable.json"

private def sharedSpending : Declarative.Model := {
  moduleName := "Formal.Universal.TxModels.Definitions.TxM016"
  runnable := Formal.Universal.TxModels.TxM016.runnable }

def planFor (propertyId : String) (p : Declarative.Property) (blueprint : System.FilePath)
    (model : Declarative.Model := sharedSpending) : IO GenerationPlan := do
  let t := (← IO.ofExcept ((← Input.read blueprint selector).mapError toString)).target
  let hash ← IO.ofExcept (Preparation.Program.scriptHashHex t.compiledCode)
  check "shared vacuity control pins the frozen never_accept V3 program"
    (hash == "eaef4b02e2a6b394858ca3d4c69e47123e9e1ecb0ea69a050069aacf" &&
     t.plutusVersion == "v3" && t.declaredPurposes == #[.spend])
  IO.ofExcept ((Declarative.generate propertyId p model t "Generated").mapError toString)

/-- Re-assess the declaration-scoped Lean output from a completed installed workflow run. -/
def checkRun (propertyId : String) (property : Declarative.Property) (root : System.FilePath)
    (model : Declarative.Model := sharedSpending) : IO Unit := do
  let root ← IO.FS.realPath root
  let modelId := model.runnable.metadata.id
  let dir := root / "validators" / selector / s!"{propertyId}-v1-{modelId}"
  let plan ← planFor propertyId property (dir / "input.json") model
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "execution.json")))
  let saved ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "check-result.json")))
  let skipped := saved.getObjValAs? (Array String) "skipped_components"
  check "the assessment retains the eligibility exclusions from the native plan"
    (if plan.skippedComponents.isEmpty then (saved.getObjVal? "skipped_components").toOption.isNone
     else skipped.toOption == some plan.skippedComponents)
  check "shared rejecting control completed both jobs inside the recorded budget"
    ((manifest.getObjValAs? String "state").toOption == some "completed" &&
     (manifest.getObjValAs? Nat "budgetMs").toOption == some 300000 &&
     (manifest.getObjValAs? String "target").toOption == some selector &&
     (manifest.getObjVal? "problems").toOption == some (.arr #[]) &&
     (manifest.getObjVal? "retention_errors").toOption == some (.arr #[]))
  let modules ← IO.ofExcept (manifest.getObjVal? "modules" >>= Json.getArr?)
  check "the executed modules follow the complete generated plan"
    ((← modules.mapM (stringField · "name")) == plan.modules.map (·.name))
  let mut jobs := #[]
  let mut problems := #[]
  for (m, entry) in plan.modules.zip modules do
    let path := dir / ((m.name.replace "." "/") ++ ".lean")
    check s!"captured {m.name} matches the real program, model and generated goals"
      ((← IO.FS.readFile path) == m.source)
    let moduleJobs := plan.jobs.filter (·.moduleName == m.name)
    if moduleJobs.isEmpty then continue
    let capturedPath := System.FilePath.mk (← stringField entry "path")
    let expectedCode : UInt32 := if moduleJobs.any (·.role == .applicability) then 1 else 0
    check s!"{m.name} finished with the expected scoped control observations"
      ((entry.getObjValAs? Nat "exitCode").toOption == some expectedCode.toNat &&
       (entry.getObjValAs? Bool "timedOut").toOption == some false)
    let (observed, issues) := Executor.Diagnostics.observe m capturedPath moduleJobs {
      state := .finished, exitCode := some expectedCode,
      stdout := ← IO.FS.readFile (path.withExtension "stdout.log")
      stderr := ← IO.FS.readFile (path.withExtension "stderr.log") }
    jobs := jobs ++ observed
    problems := problems ++ issues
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
  for ((job, expected), row) in (plan.jobs.zip #["valid", "falsified"]).zip assessed do
    let some record := raw.find? (fun item =>
      (item.getObjValAs? String "name").toOption == some job.name &&
      (item.getObjValAs? String "module").toOption == some job.moduleName)
      | throw (IO.userError s!"missing {job.moduleName}.{job.name} in execution.json")
    for item in #[record, row] do
      check s!"{job.name}: retained job matches scoped evidence"
        ((← stringField item "name") == job.name && (← stringField item "module") == job.moduleName &&
         (← stringField item "role") == job.role.label && (← stringField item "statement") == job.statement &&
         (← stringField item "observed") == expected && (item.getObjValAs? Bool "evidenceComplete").toOption == some true)
    check s!"{job.name}: retained component matches the generated obligation"
      (#[record, row].all fun item => (item.getObjValAs? String "component").toOption == job.component)
    check s!"{job.name}: shared-model scope and inconclusive row retained"
      ((← stringField record "txModelId") == modelId && (← stringField record "property") == propertyId &&
       (← stringField row "status") == "INCONCLUSIVE")
  IO.println "Shared never_accept readback passed: valid conditional, falsified applicability, inconclusive check."

end Formal.Universal.Workflow.Tests.VacuityControl
