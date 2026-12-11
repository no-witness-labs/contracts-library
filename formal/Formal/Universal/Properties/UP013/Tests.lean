import Formal.Universal.Properties.UP013.Tests.SharedActions
import Formal.Universal.Properties.UP013.Tests.CandidateRouting
import Formal.Universal.Properties.UP013.Tests.Domains
import Formal.Universal.Properties.UP013.Run
import Formal.Universal.Properties.UP013.Tests.Parity
import Formal.Universal.Workflow.Declarative.Catalogue
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Tests.Support

namespace Formal.Universal.Properties.UP013.Tests

open Lean Formal.Universal.Workflow Formal.Universal.Workflow.Declarative Formal.Universal.Workflow.Tests.Support

private def models : Array Model := #[
  { moduleName := "Formal.Universal.TxModels.Definitions.TxM007", runnable := TxModels.TxM007.runnable },
  { moduleName := "Formal.Universal.TxModels.Definitions.TxM008", runnable := TxModels.TxM008.runnable },
  { moduleName := "Formal.Universal.TxModels.Definitions.TxM016", runnable := TxModels.TxM016.runnable }]

private def property (run : PropertyRun := UP013.run) : Property := {
  run
  runModule := "Formal.Universal.Properties.UP013.Run"
  definitionModule := "Formal.Universal.Properties.UP013.Definition"
  metadataPath := "Formal/Universal/Properties/UP013/metadata.json" }

private def contains (source fragment : String) : Bool := (source.splitOn fragment).length > 1

private def expectError (label : String) (kind : Generator.ErrorKind)
    (result : Except Generator.Error GenerationPlan) : IO Unit := do
  match result with
  | .error error => check label (error.kind == kind)
  | .ok _ => throw (IO.userError s!"FAIL: {label}: generated an unexpected plan")

def unit : IO Unit := do
  let catalogue ← IO.ofExcept (← Catalogue.load #[property] models)
  let ids : Array CheckId := #[
    { propertyId := "UP-013", definitionVersion := 1, modelId := "TxM-007" },
    { propertyId := "UP-013", definitionVersion := 1, modelId := "TxM-008" },
    { propertyId := "UP-013", definitionVersion := 1, modelId := "TxM-016" }]
  check "UP-013 registers Claim, Cancel and shared spending" (catalogue.checks == ids)
  check "the rejection check keeps the original bound, names, and applicability"
    (UP013.run.fuel == 1000000 && UP013.run.theoremPrefix == "unboundedRange" &&
     UP013.run.applicability.isSome)
  let metadata ← IO.ofExcept (← PropertyDefinition.readRecord (property).metadataPath)
  check "metadata identifies the native UP-013 definition"
    (metadata.id? == some "UP-013" && metadata.version? == some 1 &&
     metadata.primary? == some "Formal.Universal.Properties.UP013.statement")
  let input ← IO.ofExcept ((← Input.read "Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json"
    "linear_vesting.linear_vesting").mapError toString)
  check "the supplied fixture is the reference artifact"
    (input.target.compiledCode == TxModels.Artifacts.LinearVesting.referenceCompiledCode)
  let referenceHash ← IO.ofExcept (Preparation.Program.scriptHashHex input.target.compiledCode)
  check "the reference program retains its standalone script hash"
    (referenceHash == Formal.Universal.Standalone.LinearVesting.scriptHashHex)
  let legacyTypes ← IO.FS.readFile "Formal/Universal/Standalone/LinearVesting/Types.lean"
  check "the frozen evaluator embeds the same reference bytes"
    (contains legacyTypes s!"singleCborEncodedScriptFromHexM {reprStr input.target.compiledCode}")
  let alternate ← IO.ofExcept ((← Input.read
    "Formal/Universal/Workflow/Tests/Profiles/Inputs/linear-vesting-aiken-1.1.21.json"
    "linear_vesting.linear_vesting").mapError toString)
  check "the rebuilt vesting program matches the second admitted artifact"
    (alternate.target.compiledCode == TxModels.Artifacts.LinearVesting.aiken1121CompiledCode &&
     alternate.target.compiledCode != input.target.compiledCode)
  let examples ← #["vault", "linear-vesting", "distribution-receipt", "quorum-certificate"].mapM fun project => do
    let validator := project.replace "-" "_"
    IO.ofExcept ((← Input.read s!"Formal/Universal/Workflow/Tests/Projects/{project}/plutus.json"
      s!"{validator}.{validator}").mapError toString)
  let #[vault, rebuiltVesting, _, _] := examples | throw (IO.userError "expected four example programs")
  check "the runnable vesting example matches the pinned second program"
    (rebuiltVesting.target.compiledCode == alternate.target.compiledCode)
  let parameter : ArgumentDescription := {
    schema := Json.mkObj [("dataType", .str "integer")], title := none, description := none }
  for (id, action) in ids.zip #["claim", "cancel", "spend"] do
    let configured ← IO.ofExcept (catalogue.loadCheck id)
    let some selected := UP013.run.models.find? (·.id == id.modelId)
      | throw (IO.userError "missing selected model")
    let some model := models.find? (·.runnable.metadata.id == id.modelId)
      | throw (IO.userError "missing native model")
    let nativeMetadata ← IO.ofExcept (TransactionModel.parse model.runnable.metadata.toJson)
    let binding := configured.context.binding
    check s!"{id.modelId}: property and model snapshots retain the selected identity"
      (configured.context.propertyDefinition == metadata && binding.txModel == nativeMetadata &&
       binding.combinedCheck.propertyId? == some "UP-013" &&
       binding.combinedCheck.definitionVersion? == some 1 &&
       binding.combinedCheck.txModelId? == some id.modelId)
    check s!"{id.modelId}: every pairing limitation reaches the binding"
      (!selected.limitations.isEmpty &&
       (binding.combinedCheck.toJson.getObjVal? "limitations").toOption ==
         some (toJson selected.limitations))
    let acceptedTargets := if id.modelId == "TxM-016" then #[input] ++ examples else #[input, rebuiltVesting]
    for included in acceptedTargets do
      let plan ← IO.ofExcept ((Generator.generateOne configured included.target "Generated.UP013").mapError toString)
      let [mainJob, support] := plan.jobs.toList
        | throw (IO.userError "expected one rejection job and one applicability job")
      check s!"{id.modelId}: both expected-Valid obligations retain the binding and scope"
        (plan.propertyDefinition == some metadata && plan.jobs.all fun job =>
          job.expected == .valid && job.propertyId == "UP-013" &&
          job.txModelId == some id.modelId && job.binding == some binding &&
          contains job.scope UP013.run.scope)
      check s!"{id.modelId}: the main obligation links only its own applicability job"
        (mainJob.name == s!"unboundedRange_{action}" && mainJob.role == .property &&
         support.name == s!"unboundedRange_{action}_applies" && support.role == .applicability &&
         support.applicability.isNone &&
         mainJob.applicability == some { moduleName := support.moduleName, name := support.name })
      check s!"{id.modelId}: formulas preserve the three premises, evaluators, and bound"
        (mainJob.statement == s!"Formal.Universal.Properties.UP013.statement validScriptContext (accepts 1000000) (rejects 1000000) {action}" &&
         support.statement == s!"Formal.Universal.Properties.UP013.applicability validScriptContext (accepts 1000000) {action}")
      let some types := plan.modules.find? (·.name == "Generated.UP013.Types")
        | throw (IO.userError "missing evaluator module")
      check s!"{id.modelId}: the prepared evaluators match the kernel parity formulas"
        (contains types.source "def args (ctx : ScriptContext) : List Term := [toTerm ctx]" &&
         contains types.source s!"def program : Program := singleCborEncodedScriptFromHexM {reprStr included.target.compiledCode}" &&
         contains types.source "def accepts (fuel : Nat) (ctx : ScriptContext) : Prop :=\n  cekExecuteProgram program (args ctx) fuel = .Halt (.VCon Const.Unit)" &&
         contains types.source "def rejects (fuel : Nat) (ctx : ScriptContext) : Prop :=\n  Formal.Universal.Support.rejectedWithin program (args ctx) fuel")
      let hash ← IO.ofExcept (Preparation.Program.scriptHashHex included.target.compiledCode)
      let [spendHandler] := included.target.handlers.toList.filter (·.purpose == some .spend)
        | throw (IO.userError "expected exactly one spending handler in the fixture")
      check s!"{id.modelId}: the prepared program and blueprint declare the same digest"
        (spendHandler.declaredHash == some hash && contains types.source s!"def scriptHashHex : String := {reprStr hash}")
      let hashArg := if id.modelId == "TxM-016" then " targetScriptHash" else ""
      check s!"{id.modelId}: generation uses the unchanged native context builder"
        (plan.modules.any fun source => source.name == "Generated.UP013.Tx" &&
          (source.source.splitOn "\n").contains s!"abbrev {action} := {model.runnable.context}{hashArg}")
      let checksModule := "Generated.UP013.Checks"
      let appliesModule := if id.modelId == "TxM-016" then "Generated.UP013.Applicability" else checksModule
      let proofModules := (#[appliesModule, checksModule].toList.eraseDups).toArray
      check s!"{id.modelId}: applicability executes independently first only on the shared model"
        (mainJob.moduleName == checksModule && support.moduleName == appliesModule &&
         plan.modules.map (·.name) == #["Generated.UP013.Types", "Generated.UP013.Tx"] ++ proofModules)
      for (job, defn) in [(mainJob, "statement"), (support, "applicability")] do
        check s!"{id.modelId}: {job.name} unfolds its native property definition"
          (plan.modules.any fun m => m.name == job.moduleName && contains m.source
            s!"theorem {job.name} :\n    {job.statement} := by\n  unfold Formal.Universal.Properties.UP013.{defn}\n  verifyUP013\n")
      check s!"{id.modelId}: no legacy blueprint namespace"
        (plan.modules.all fun m => !contains m.source "Blueprint.UnboundedRange")
    for unsupported in #[{ input.target with plutusVersion := "v2" },
        { input.target with parameters := some #[parameter] }, { input.target with handlers := #[] }] do
      expectError s!"{id.modelId}: incompatible targets stop before execution" .unsupported
        (Generator.generateOne configured unsupported "Generated.Unsupported")
    let altered := {input.target with compiledCode := input.target.compiledCode ++ "00"}
    if id.modelId == "TxM-016" then
      expectError "broad spending admission still requires valid compiled bytes" .invalidPlan
        (Generator.generateOne configured altered "Generated.Malformed")
    else
      for target in #[vault.target, altered] do
        expectError s!"{id.modelId}: other programs are outside the pinned vesting model" .unsupported
          (Generator.generateOne configured target "Generated.Unsupported")
    for (propertyId, version, modelId) in [
        ("UP-012", (1 : Int), id.modelId), ("UP-013", 2, id.modelId),
        ("UP-013", 1, "TxM-999")] do
      let malformed ← IO.ofExcept (CombinedCheck.parse (Json.mkObj [
        ("property", Json.mkObj [("id", .str propertyId), ("definition_version", toJson version)]),
        ("tx_model", .str modelId)]))
      let bad : Generator.ConfiguredCheck := { configured with
        context := { configured.context with
          binding := { binding with combinedCheck := malformed } } }
      expectError s!"{id.modelId}: inconsistent binding identity stops before execution" .invalidPlan
        (Generator.generateOne bad input.target "Generated.Malformed")
    let some otherModel := models.find? (·.runnable.metadata.id != id.modelId)
      | throw (IO.userError "missing mismatched model fixture")
    let otherMetadata ← IO.ofExcept (TransactionModel.parse otherModel.runnable.metadata.toJson)
    let mismatched : Generator.ConfiguredCheck := { configured with
      context := { configured.context with binding := { binding with txModel := otherMetadata } } }
    expectError s!"{id.modelId}: another model's metadata cannot replace its binding" .invalidPlan
      (Generator.generateOne mismatched input.target "Generated.Mismatched")
  check "an unregistered model cannot be selected"
    ((catalogue.loadCheck { propertyId := "UP-013", definitionVersion := 1, modelId := "TxM-009" }).toOption.isNone)
  for invalid in [
      { UP013.run with models := #[{ id := "TxM-999" }] },
      { UP013.run with models := #[{ id := "TxM-007" }, { id := "TxM-007" }] },
      { UP013.run with statement := { UP013.run.statement with definition := ``Nat.add } }] do
    check "unknown models, duplicate selections, and mismatched definitions are rejected"
      (← Catalogue.load #[property invalid] models).toOption.isNone
  let some firstModel := models[0]? | throw (IO.userError "missing model fixture")
  check "duplicate model exports are rejected"
    (← Catalogue.load #[property] (models.push firstModel)).toOption.isNone
  SharedActions.run
  IO.println "Declarative UP-013 unit checks passed: registration, parity, applicability links, bindings, and admission controls."

end Formal.Universal.Properties.UP013.Tests

def main : IO Unit := Formal.Universal.Properties.UP013.Tests.unit
