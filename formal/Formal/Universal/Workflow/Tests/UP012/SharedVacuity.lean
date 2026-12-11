import Formal.Universal.Properties.UP012.Run
import Formal.Universal.Workflow.Tests.VacuityControl

namespace Formal.Universal.Workflow.Tests.UP012.SharedVacuity

open Formal.Universal.Workflow Formal.Universal.Workflow.Tests.Support

private def property : Declarative.Property := {
    run := Formal.Universal.Properties.UP012.run
    runModule := "Formal.Universal.Properties.UP012.Run"
    definitionModule := "Formal.Universal.Properties.UP012.Definition"
    metadataPath := "Formal/Universal/Properties/UP012/metadata.json" }

def unit : IO Unit := do
  let plan ← VacuityControl.planFor "UP-012" property VacuityControl.fixture
  let #[claim, support] := plan.jobs | throw (IO.userError "expected two never_accept obligations")
  check "shared never_accept control links the original universal to its own applicability"
    (claim.name == "dropSigner_spend" && support.name == "dropSigner_spend_applies" &&
     claim.role == .property && support.role == .applicability &&
     claim.applicability == some ⟨support.moduleName, support.name⟩ && support.applicability.isNone &&
     claim.statement == "Formal.Universal.Properties.UP012.statement validScriptContext (accepts 1000000) (rejects 1000000) spend" &&
     support.statement == "Formal.Universal.Properties.UP012.applicability validScriptContext (accepts 1000000) spend" &&
     plan.jobs.all fun j => j.expected == .valid && j.txModelId == some "TxM-016")

def checkRun (root : System.FilePath) : IO Unit :=
  VacuityControl.checkRun "UP-012" property root

end Formal.Universal.Workflow.Tests.UP012.SharedVacuity
