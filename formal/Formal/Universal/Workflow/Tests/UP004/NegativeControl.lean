import Formal.Universal.Workflow.Tests.Support
import Formal.Universal.Workflow.Tests.UP004.Fixture

namespace Formal.Universal.Workflow.Tests.UP004.NegativeControl

open Formal.Universal.Workflow Formal.Universal.Workflow.Tests.Support

/-- The frozen permissive vault returns unit for every spending input. -/
def blueprint := "Formal/Universal/Workflow/Tests/UP001/Inputs/plutus.json"
def selector := "vault_buggy.vault_buggy"

def unit : IO Unit := do
  let target := (← IO.ofExcept ((← Input.read blueprint selector).mapError toString)).target
  let hash ← IO.ofExcept (Preparation.Program.scriptHashHex target.compiledCode)
  check "UP004 loads the frozen permissive vault"
    (hash == "5d0f747d4eb70739ff667eed99b934de3a3e5054fae1e368902078e3")
  let configured ← IO.ofExcept ((← Fixture.catalogue).loadCheck Fixture.id)
  let plan ← IO.ofExcept ((Generator.generateOne configured target "Generated").mapError toString)
  let #[job] := plan.jobs | throw (IO.userError "UP004: expected one admitted control job")
  check "permissive vault receives the real rejection-existence obligation"
    (plan.targetName == selector && plan.propertyDefinition == some configured.context.propertyDefinition &&
     job.propertyId == "UP-004" && job.name == "someRejected_spend" && job.statement == Fixture.expectedStatement &&
     job.role == .property && job.expected == .valid && job.applicability.isNone &&
     job.txModelId == some Fixture.id.modelId && job.binding == some configured.context.binding)

end Formal.Universal.Workflow.Tests.UP004.NegativeControl
