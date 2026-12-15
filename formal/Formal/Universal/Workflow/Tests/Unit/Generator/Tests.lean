import Formal.Universal.Workflow.Generator
import Formal.Universal.Workflow.Declarative.Generator
import Formal.Universal.TxModels.Definitions.TxM001

open Lean Formal.Universal.Workflow
open Formal.Universal.Workflow.Generator

namespace Formal.Universal.Workflow.Tests.Unit.Generator

private def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do throw (IO.userError s!"FAIL: {label}")

private def target (purposes : Array Purpose := #[.spend]) : TargetDescription :=
  { name := "fixture.target", plutusVersion := "v3", compiledCode := "480100002221200101"
    handlers := purposes.map fun p =>
      { name := s!"fixture.target.{p.name}", purpose := some p,
        datum := none, redeemer := none, declaredHash := none }
    parameters := none, definitions := none, compiler := none }

private def componentPlan (names : Array String) (supportFirst := false) :=
  let goal : Declarative.Goal := { definition := `Fixture.statement, arguments := #[] }
  let model : Declarative.Model := ⟨"Fixture.Model", Formal.Universal.TxModels.TxM001.runnable⟩
  let property : Declarative.Property := {
    runModule := "Fixture.Run", definitionModule := "Fixture.Definition", metadataPath := "fixture.json"
    run := { models := #[{ id := "TxM-001" }], theoremPrefix := "rule", statement := goal,
             fuel := 1, scope := "component generation", applicabilityFirst := fun _ => supportFirst,
             components := fun _ => names.map fun name =>
               { name, statement := goal, applicability := goal } } }
  Declarative.generate "fixture" property model target "Generated"

private def componentNames : IO Unit := do
  let badName := "invalid or duplicate component name"
  let collision := "duplicate generated theorem name"
  for (names, reason) in [(#[""], badName), (#["disallowed name"], badName),
      (#["part", "part"], badName), (#["part", "part_applies"], collision)] do
    match componentPlan names with
    | .error e => check s!"bad component names {names} rejected" (e.kind == .invalidPlan && e.message == reason)
    | .ok _ => throw (IO.userError s!"bad component names accepted: {names}")

private def componentModules : IO Unit := do
  let names := #["first", "second"]
  let grouped ← IO.ofExcept ((componentPlan names).mapError toString)
  check "ordinary linked component claims and witnesses share a module"
    (grouped.modules.map (·.name) == #["Generated.Types", "Generated.Tx", "Generated.Checks"])
  let separate ← IO.ofExcept ((componentPlan names true).mapError toString)
  check "each support completes before its claim and the next component"
    (separate.modules.map (·.name) == #["Generated.Types", "Generated.Tx",
      "Generated.Applicability_first", "Generated.Checks_first",
      "Generated.Applicability_second", "Generated.Checks_second"])
  for name in names do
    let claim := separate.jobs.find? fun j => j.component == some name && j.role == .property
    let support := separate.jobs.find? fun j => j.component == some name && j.role == .applicability
    let some c := claim | throw (IO.userError "missing component claim")
    let some s := support | throw (IO.userError "missing component support")
    check "link identifies the component's independent support" (c.moduleName != s.moduleName &&
      c.applicability == some { moduleName := s.moduleName, name := s.name })

def run : IO Unit := do
  componentNames
  componentModules
  let sampleProvider : Provider := {
    id := "fixture-witness"
    generate := fun input modulePrefix => .ok {
      targetName := input.name
      modules := #[⟨s!"{modulePrefix}.Checks", "-- fixture source\n"⟩]
      jobs := #[{ propertyId := "fixture-witness", name := "witness",
                  moduleName := s!"{modulePrefix}.Checks", statement := "False",
                  expected := .falsified, scope := "fixture only" }] } }
  match generate sampleProvider target "Generated.Other" with
  | .ok result =>
    let some job := result.jobs[0]? | throw (IO.userError "missing sample job")
    check "engine accepts another provider and expectation"
      (result.status == .ready && job.propertyId == "fixture-witness" && job.expected == .falsified)
  | .error error => throw (IO.userError (toString error))
  for invalid in ["", ".Broken", "lower.Case", "Generated.Type", "Generated.X;#eval"] do
    match generate sampleProvider target invalid with
    | .error error => check "unsafe module prefix rejected" (error.kind == .invalidNamespace)
    | .ok _ => throw (IO.userError s!"unsafe module prefix accepted: {invalid}")

  let emptyProvider : Provider := {
    id := "empty-fixture"
    generate := fun input _ => .ok { targetName := input.name, modules := #[], jobs := #[] } }
  match generate emptyProvider target "Generated.Empty" with
  | .ok result => check "empty plan is explicit" (result.status == .noObligations && result.jobs.isEmpty)
  | .error error => throw (IO.userError (toString error))
  IO.println "Generic Generator checks passed."

end Formal.Universal.Workflow.Tests.Unit.Generator

def main : IO Unit := Formal.Universal.Workflow.Tests.Unit.Generator.run
