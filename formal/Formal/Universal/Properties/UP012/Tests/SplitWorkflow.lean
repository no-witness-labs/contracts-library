import Formal.Universal.Properties.UP012.Tests.SplitInputs
import Formal.Universal.Properties.UP012.Run
import Formal.Universal.Workflow.Declarative.Catalogue

/-! Compare generated jobs for the test-only split input. The one
    proof-method change must be confined to the applicability module. -/

namespace Formal.Universal.Properties.UP012.Tests.SplitWorkflow

open Workflow Workflow.Declarative

private def model : Model := {
  moduleName := "Formal.Universal.Properties.UP012.Tests.SplitInputs"
  runnable := {
    metadata := {
      id := "TxM-997", title := "Optional payment split (test only)", plutus_version := "v3"
      description := "Shared spending with an optional split of a second ADA key payment." }
    admission := .unparameterizedSpendingV3
    bindTargetHash := true
    context := ``SplitInputs.spend } }

def id : CheckId := ⟨"UP-012", 1, model.runnable.metadata.id⟩

def configured (reuse : Bool) : IO Generator.ConfiguredCheck := do
  let run := { UP012.run with
    models := #[{ id := id.modelId, limitations := #[
      "Test-only comparison. The first signer need not be a required signer."] }]
    components := fun _ => #[]
    proofFor := fun _ job =>
      if reuse && job.role == .applicability then
        some ⟨"Formal.Universal.Properties.UP012.Tests.SplitReuse", "verifySplitSupport"⟩
      else none }
  let property : Property := {
    run
    runModule := "Formal.Universal.Properties.UP012.Run"
    definitionModule := "Formal.Universal.Properties.UP012.Definition"
    metadataPath := "Formal/Universal/Properties/UP012/metadata.json" }
  let catalogue ← IO.ofExcept (← Catalogue.load #[property] #[model])
  IO.ofExcept (catalogue.loadCheck id)

def compare (target : TargetDescription) : IO GenerationPlan := do
  let prior ← IO.ofExcept ((Generator.generateOne (← configured false) target "Generated").mapError toString)
  let plan ← IO.ofExcept ((Generator.generateOne (← configured true) target "Generated").mapError toString)
  let #[main, support] := plan.jobs | throw (IO.userError "expected a linked UP-012 pair")
  unless main.statement == s!"{``statement} validScriptContext (accepts 1000000) (rejects 1000000) spend" &&
      support.statement == s!"{``applicability} validScriptContext (accepts 1000000) spend" &&
      main.role == .property && support.role == .applicability &&
      main.applicability == some ⟨support.moduleName, support.name⟩ &&
      plan.modules.map (·.name) == #["Generated.Types", "Generated.Tx", support.moduleName, main.moduleName] &&
      prior.modules.map (·.name) == plan.modules.map (·.name) do
    throw (IO.userError "split comparison changed the generated obligations")
  for (before, after) in prior.modules.zip plan.modules do
    let expected := if after.name == support.moduleName then
      (before.source.replace "import Generated.Tx\n"
        "import Generated.Tx\nimport Formal.Universal.Properties.UP012.Tests.SplitReuse\n").replace
        "  verifyUP012\n" "  verifySplitSupport\n"
      else before.source
    unless after.source == expected &&
        (after.source != before.source) == (after.name == support.moduleName) do
      throw (IO.userError s!"unexpected proof change in {after.name}")
  return plan

end Formal.Universal.Properties.UP012.Tests.SplitWorkflow
