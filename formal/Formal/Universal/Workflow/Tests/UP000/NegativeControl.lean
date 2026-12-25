import Formal.Universal.Workflow.Tests.Support
import Formal.Universal.Workflow.Tests.UP000.Fixture

namespace Formal.Universal.Workflow.Tests.UP000.NegativeControl

open Formal.Universal.Workflow Formal.Universal.Workflow.Tests.Support

/-- The compiled Aiken control returns False for spending and fails on other purposes. -/
def blueprint := "Formal/Universal/Workflow/Tests/UP012/Inputs/reusable.json"
def selector := "never_accept.never_accept"

def unit : IO Unit := do
  let target := (← IO.ofExcept ((← Input.read blueprint selector).mapError toString)).target
  let hash ← IO.ofExcept (Preparation.Program.scriptHashHex target.compiledCode)
  check "the control loads the frozen never_accept spending program"
    (hash == "eaef4b02e2a6b394858ca3d4c69e47123e9e1ecb0ea69a050069aacf")
  let catalogue ← Fixture.catalogue
  let configured ← IO.ofExcept (catalogue.loadCheck Fixture.id)
  let plan ← IO.ofExcept ((Generator.generateOne configured target "Generated").mapError toString)
  let #[job] := plan.jobs | throw (IO.userError "UP-000: expected one admitted control obligation")
  check "the rejecting validator receives the genuine acceptance check"
    (plan.targetName == selector && plan.propertyDefinition == some configured.context.propertyDefinition &&
     configured.context.propertyDefinition.primary? == some "Formal.Universal.Properties.UP000.statement" &&
     job.statement == Fixture.expectedStatement && job.name == "someAccepted_spend" &&
     job.role == .property && job.expected == .valid &&
     job.txModelId == some Fixture.id.modelId && job.binding == some configured.context.binding)
  let some source := plan.modules.find? (·.name == "Generated.Checks")
    | throw (IO.userError "UP-000: missing generated check module")
  check "the negative control uses the registered witness search and fallback"
    ((source.source.splitOn "\n").contains "  verifyUP000 0 1 0 0")
  IO.println "UP-000 admitted the frozen rejecting control for the shared spending model."

end Formal.Universal.Workflow.Tests.UP000.NegativeControl
