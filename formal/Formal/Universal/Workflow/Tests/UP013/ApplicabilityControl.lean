import Formal.Universal.Workflow.Assessor
import Formal.Universal.Workflow.Tests.Support
import Formal.Universal.Workflow.Tests.UP013.Fixture

namespace Formal.Universal.Workflow.Tests.UP013.ApplicabilityControl

open Formal.Universal.Workflow Formal.Universal.Workflow.Tests.Support

/-- Exercise the native component links using synthetic in-memory observations. -/
def unit : IO Unit := do
  let catalogue ← Fixture.catalogue
  let input ← Fixture.input
  let configured ← IO.ofExcept (catalogue.loadCheck Fixture.merged)
  let original ← IO.ofExcept ((Generator.generateOne configured input.target "Generated").mapError toString)
  let plan := { original with
    targetName := "UP-013-applicability-control"
    jobs := original.jobs.map fun job =>
      { job with propertyId := "UP-013-applicability-control", binding := none }
    propertyDefinition := none
    bindingsRequired := false }
  check "the admitted merged model has three component pairs" (plan.validateBindings.isOk && plan.jobs.size == 6)
  let baseline : Executor.Result := {
    state := .completed
    jobs := plan.jobs.map fun job => { job, observed := .valid, evidenceComplete := true } }
  let qualified := Assessor.assessPlan plan baseline
  check "three supported valid component claims qualify as PASS"
    (qualified.status == .pass && qualified.problems.isEmpty && qualified.rows.size == 6 &&
     qualified.rows.all fun row => row.status == .pass && row.observed == some .valid)
  check "controlled observations have no execution evidence or official attribution"
    (qualified.evidenceDirectory.isNone && qualified.propertyDefinition.isNone &&
     baseline.modules.isEmpty && baseline.directory.isNone &&
     qualified.rows.all fun row => row.job.propertyId == "UP-013-applicability-control" && row.job.binding.isNone)
  for component in #["claim", "cancel", "shared"] do
    let #[main, support] := plan.jobs.filter (·.component == some component)
      | throw (IO.userError s!"expected the {component} property and support pair")
    check "each component links its property to its own applicability witness"
      (main.role == .property && support.role == .applicability &&
       main.applicability == some ⟨support.moduleName, support.name⟩ && support.applicability.isNone)
    for observed in #[some Executor.ObservedResult.falsified, some .inconclusive, none] do
      let jobs := match observed with
        | some value => baseline.jobs.map fun row =>
            if row.job.name == support.name then { row with observed := value } else row
        | none => baseline.jobs.filter (·.job.name != support.name)
      let assessment := Assessor.assessPlan plan { baseline with jobs }
      let #[mainRow, supportRow] := assessment.rows.filter (·.job.component == some component)
        | throw (IO.userError s!"missing assessed {component} pair")
      let others := assessment.rows.filter (·.job.component != some component)
      check "another component's valid witness cannot qualify this claim"
        (assessment.status == .inconclusive && assessment.problems.isEmpty &&
         mainRow.status == .inconclusive && supportRow.status == .inconclusive &&
         mainRow.observed == some .valid && mainRow.evidenceComplete &&
         supportRow.observed == observed && supportRow.evidenceComplete == observed.isSome &&
         others.size == 4 && others.all fun row => row.status == .pass && row.evidenceComplete)
      let reason := if observed == some .falsified then "no applicable scenario in this model"
        else "applicability was not established"
      check "missing or unqualified applicability explains the affected component result"
        (mainRow.issues.contains reason && !supportRow.issues.isEmpty &&
         (observed.isSome || supportRow.issues.contains "missing job observation"))
  let interrupted := Assessor.assessPlan plan { baseline with
    state := .timedOut
    jobs := baseline.jobs.map fun row =>
      if row.job.component == some "shared" && row.job.role == .property then
        { job := row.job, issues := #["execution time budget exhausted"] }
      else row }
  let sharedClaim := interrupted.rows.filter fun row => row.job.component == some "shared" && row.job.role == .property
  let #[unresolved] := sharedClaim | throw (IO.userError "missing shared claim")
  check "a shared proof timeout retains both scoped PASSes and shared applicability"
    (interrupted.status == .inconclusive && unresolved.status == .inconclusive && !unresolved.evidenceComplete &&
     (interrupted.rows.filter (·.job.name != unresolved.job.name)).size == 5 &&
     interrupted.rows.all fun row => row.job.name == unresolved.job.name ||
       (row.status == .pass && row.observed == some .valid && row.evidenceComplete))
  IO.println "UP013 applicability qualification controls passed (in-memory observations only)."

end Formal.Universal.Workflow.Tests.UP013.ApplicabilityControl
