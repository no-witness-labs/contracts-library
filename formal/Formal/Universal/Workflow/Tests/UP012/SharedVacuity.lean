import Formal.Universal.Properties.UP012.Run
import Formal.Universal.Properties.UP012.Tests.Historical
import Formal.Universal.TxModels.Definitions.TxM020
import Formal.Universal.Workflow.Tests.VacuityControl

namespace Formal.Universal.Workflow.Tests.UP012.SharedVacuity

open Formal.Universal.Workflow Formal.Universal.Workflow.Tests.Support

private def property : Declarative.Property := {
    run := Formal.Universal.Properties.UP012.run
    runModule := "Formal.Universal.Properties.UP012.Run"
    definitionModule := "Formal.Universal.Properties.UP012.Definition"
    metadataPath := "Formal/Universal/Properties/UP012/metadata.json" }

private def model : Declarative.Model := {
    moduleName := "Formal.Universal.TxModels.Definitions.TxM020"
    runnable := Formal.Universal.TxModels.TxM020.runnable }

def unit : IO Unit := do
  let plan ← VacuityControl.planFor "UP-012" property VacuityControl.fixture model
  check "never_accept admits keyDatum and shared, and excludes both vesting profiles"
    (plan.skippedComponents == #["claim", "cancel"] && plan.jobs.size == 4)
  for profile in #["keyDatum", "shared"] do
    let #[claim, support] := plan.jobs.filter (·.component == some profile)
      | throw (IO.userError s!"expected two never_accept obligations for {profile}")
    let name := s!"dropSigner_spend_{profile}"
    check s!"{profile} links its own claim to its independently compiled applicability"
      (claim.name == name && support.name == name ++ "_applies" &&
       claim.moduleName == s!"Generated.Checks_{profile}" &&
       support.moduleName == s!"Generated.Applicability_{profile}" &&
       claim.role == .property && support.role == .applicability &&
       claim.applicability == some ⟨support.moduleName, support.name⟩ && support.applicability.isNone &&
       claim.statement == s!"Formal.Universal.Properties.UP012.statement validScriptContext (accepts 1000000) (rejects 1000000) (spend .{profile})" &&
       support.statement == s!"Formal.Universal.Properties.UP012.applicability validScriptContext (accepts 1000000) (spend .{profile})" &&
       #[claim, support].all fun j => j.expected == .valid && j.txModelId == some "TxM-020")

def checkRun (root : System.FilePath) : IO Unit := do
  let id ← VacuityControl.recordedModel root "UP-012" model.runnable.metadata.id
  if id == model.runnable.metadata.id then
    VacuityControl.checkRun "UP-012" property root model
  else
    let historical := Formal.Universal.Properties.UP012.Tests.Historical.run
    VacuityControl.checkRun "UP-012" { property with run := historical } root

end Formal.Universal.Workflow.Tests.UP012.SharedVacuity
