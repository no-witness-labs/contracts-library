import Formal.Universal.Properties.Tests.SpendingTime
import Formal.Universal.TxModels.Definitions.TxM023
import Formal.Universal.Properties.UP004.Tests.ActionWitnesses
import Formal.Universal.Properties.UP004.Tests.Search
import Formal.Universal.Properties.UP004.Run
import Formal.Universal.Properties.UP004.Tests.Parity
import Formal.Universal.Properties.UP004.Tests.Families
import Formal.Universal.Workflow.Declarative.Catalogue
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Tests.Support

namespace Formal.Universal.Properties.UP004.Tests

open Lean Formal.Universal.Workflow Formal.Universal.Workflow.Declarative Formal.Universal.Workflow.Tests.Support

private def model : Model := {
  moduleName := "Formal.Universal.TxModels.Definitions.TxM023"
  runnable := TxModels.TxM023.runnable }

private def id : CheckId := ⟨"UP-004", 1, "TxM-023"⟩

private def property (run : PropertyRun := UP004.run) : Property := {
  run
  runModule := "Formal.Universal.Properties.UP004.Run"
  definitionModule := "Formal.Universal.Properties.UP004.Definition"
  metadataPath := "Formal/Universal/Properties/UP004/metadata.json" }

private def contains (source fragment : String) : Bool := (source.splitOn fragment).length > 1

private def expectError (label : String) (kind : Generator.ErrorKind)
    (result : Except Generator.Error GenerationPlan) : IO Unit := do
  match result with
  | .error error => check label (error.kind == kind)
  | .ok _ => throw (IO.userError s!"FAIL: {label}: generated an unexpected plan")

private def checkPlan (configured : Generator.ConfiguredCheck) (target : TargetDescription) : IO Unit := do
  let plan ← IO.ofExcept ((Generator.generateOne configured target "Generated.UP004").mapError toString)
  let #[job] := plan.jobs | throw (IO.userError "expected one rejection existence obligation")
  check s!"{target.name}: one bound property obligation at the registered fuel" (
    job.propertyId == id.propertyId && job.txModelId == some id.modelId &&
    job.role == .property && job.expected == .valid && job.applicability.isNone &&
    job.name == "someRejected_spend" && job.binding == some configured.context.binding &&
    plan.propertyDefinition == some configured.context.propertyDefinition &&
    job.statement == "Formal.Universal.Properties.UP004.statement validScriptContext (rejects 1000000) spend")
  let some checks := plan.modules.find? (·.name == "Generated.UP004.Checks")
    | throw (IO.userError "missing generated rejection check")
  let some types := plan.modules.find? (·.name == "Generated.UP004.Types")
    | throw (IO.userError "missing generated program")
  let some tx := plan.modules.find? (·.name == "Generated.UP004.Tx")
    | throw (IO.userError "missing generated transaction model")
  let hash ← IO.ofExcept (Preparation.Program.scriptHashHex target.compiledCode)
  let some bytes := PlutusCore.UPLC.ScriptEncoding.Internal.hexStringToString hash.data []
    | throw (IO.userError "invalid target hash")
  check s!"{target.name}: evaluate the actual supplied program on the hash-bound spend" (
    contains types.source s!"singleCborEncodedScriptFromHexM {reprStr target.compiledCode.toLower}" &&
    contains types.source s!"def targetScriptHash : ByteString := ⟨{reprStr (String.mk bytes)}⟩" &&
    contains tx.source "abbrev spend := Formal.Universal.TxModels.TxM023.spend targetScriptHash" &&
    contains types.source "Formal.Universal.Support.rejectedWithin program (args ctx) fuel" &&
    contains checks.source "unfold Formal.Universal.Properties.UP004.statement\n  verifyUP004")

private def checkSearch (configured : Generator.ConfiguredCheck) : IO Unit := do
  let input ← IO.ofExcept ((← Input.read "Formal/Universal/Properties/Tests/TwoActions/blueprint.json"
    "action_gate.action_gate").mapError toString)
  let planFor := fun target => IO.ofExcept
    ((Generator.generateOne configured target "Generated.UP004").mapError toString)
  let original ← planFor input.target
  let unknown ← planFor {input.target with definitions := none}
  let checkSource := fun (plan : GenerationPlan) =>
    (plan.modules.find? (·.name == "Generated.UP004.Checks")).map (·.source)
  let some source := checkSource unknown | throw (IO.userError "missing rejection check")
  check "constructor hints change only the proof call, leaving the full proposition available"
    (original.jobs.map (·.statement) == unknown.jobs.map (·.statement) &&
     contains source "verifyUP004\n" &&
     checkSource original == some (source.replace "verifyUP004\n" "verifyUP004 1 0 1 0 0 1\n"))
  let tag := fun (i : Nat) => Json.mkObj [("dataType", .str "constructor"),
    ("index", toJson i), ("fields", .arr #[]), ("title", .str "arbitrary input")]
  let red : ArgumentDescription := {
    schema := Json.mkObj [("anyOf", .arr #[tag 41, tag 7])],
    title := none, description := none }
  let handlers := input.target.handlers.map (fun h => {h with redeemer := some red})
  let sparse ← planFor {input.target with handlers}
  check "sparse tags preserve declaration order and ignore names"
    (checkSource sparse == some (source.replace "verifyUP004\n" "verifyUP004 1 0 1 0 41 7\n"))
  let untyped ← planFor {input.target with
    handlers := input.target.handlers.map (fun h => {h with datum := none})}
  check "an untyped datum still permits declared fieldless comparisons"
    (checkSource untyped == some (source.replace "verifyUP004\n" "verifyUP004 0 0 1\n"))
  Search.actions input.target
  Search.output

def unit : IO Unit := do
  let catalogue ← IO.ofExcept (← Catalogue.load #[property] #[model])
  check "UP-004 has one model, unchanged evaluator bound and no separate applicability job"
    (catalogue.checks == #[id] && UP004.run.fuel == 1000000 && UP004.run.applicability.isNone)
  let configured ← IO.ofExcept (catalogue.loadCheck id)
  checkSearch configured
  let metadata ← IO.ofExcept (← PropertyDefinition.readRecord (property).metadataPath)
  let binding := configured.context.binding
  check "the compiled plan carries the property definition and model limitations" (
    configured.context.propertyDefinition == metadata && metadata.primary? == some (``statement).toString &&
    binding.combinedCheck.propertyId? == some id.propertyId &&
    binding.combinedCheck.definitionVersion? == some id.definitionVersion &&
    binding.combinedCheck.txModelId? == some id.modelId &&
    binding.txModel.id? == some id.modelId && binding.txModel.plutusVersion? == some "v3" &&
    !UP004.run.models[0]!.limitations.isEmpty &&
    (binding.combinedCheck.toJson.getObjVal? "limitations").toOption == some (toJson UP004.run.models[0]!.limitations))
  for old in #["TxM-007", "TxM-008", "TxM-010", "TxM-011", "TxM-016"] do
    check s!"{old}: the retired binding cannot silently select another family"
      (catalogue.loadCheck { id with modelId := old }).toOption.isNone
  let reference ← IO.ofExcept ((← Input.read "Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json"
    "linear_vesting.linear_vesting").mapError toString)
  checkPlan configured reference.target
  let projects := "Formal/Universal/Workflow/Tests/Projects/"
  for (folder, selector) in #[("vault", "vault.vault"), ("linear-vesting", "linear_vesting.linear_vesting"),
      ("distribution-receipt", "distribution_receipt.distribution_receipt"),
      ("quorum-certificate", "quorum_certificate.quorum_certificate")] do
    let input ← IO.ofExcept ((← Input.read (projects ++ folder ++ "/plutus.json") selector).mapError toString)
    checkPlan configured input.target
  let target := reference.target
  let parameter : ArgumentDescription := {
    schema := Json.mkObj [("dataType", .str "integer")], title := none, description := none }
  for unsupported in #[{ target with plutusVersion := "v2" },
      { target with parameters := some #[parameter] },
      { target with handlers := target.handlers.filter (·.purpose != some .spend) }] do
    expectError "a non-V3, unapplied or non-spending target stops before evaluation" .unsupported
      (Generator.generateOne configured unsupported "Generated.Unsupported")
  expectError "malformed compiled bytes cannot be reported as a rejection witness" .invalidPlan
    (Generator.generateOne configured { target with compiledCode := target.compiledCode ++ "00" } "Generated.Invalid")
  for (propertyId, version, modelId) in [("UP-000", (1 : Int), id.modelId),
      (id.propertyId, 2, id.modelId), (id.propertyId, 1, "TxM-999")] do
    let malformed ← IO.ofExcept (CombinedCheck.parse (Json.mkObj [
      ("property", Json.mkObj [("id", .str propertyId), ("definition_version", toJson version)]),
      ("tx_model", .str modelId)]))
    let bad : Generator.ConfiguredCheck := { configured with context := {
      configured.context with binding := { binding with combinedCheck := malformed } } }
    expectError "inconsistent binding identity stops before evaluation" .invalidPlan
      (Generator.generateOne bad target "Generated.Invalid")
  for invalid in [
      { UP004.run with models := #[{ id := "TxM-999" }] },
      { UP004.run with models := #[{ id := id.modelId }, { id := id.modelId }] },
      { UP004.run with statement := { UP004.run.statement with definition := ``Nat.add } }] do
    check "inconsistent model or definition is rejected" (← Catalogue.load #[property invalid] #[model]).toOption.isNone
  check "duplicate model exports are rejected" (← Catalogue.load #[property] #[model, model]).toOption.isNone
  ActionWitnesses.run
  IO.println "Declarative UP-004 unit checks passed: shared model, explicit rejection and action witnesses."

end Formal.Universal.Properties.UP004.Tests

def main : IO Unit := Formal.Universal.Properties.UP004.Tests.unit
