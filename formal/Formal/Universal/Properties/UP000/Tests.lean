import Formal.Universal.Properties.Tests.SpendingTime
import Formal.Universal.Properties.UP000.Run
import Formal.Universal.Properties.UP000.Tests.ActionWitnesses
import Formal.Universal.Properties.UP000.Tests.Parity
import Formal.Universal.Properties.UP000.Tests.SharedFamily
import Formal.Universal.Properties.UP000.Tests.WitnessSearch
import Formal.Universal.TxModels.Definitions.TxM023
import Formal.Universal.Workflow.Declarative.Catalogue
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Tests.Support

namespace Formal.Universal.Properties.UP000.Tests

open Lean Formal.Universal.Workflow Formal.Universal.Workflow.Declarative Formal.Universal.Workflow.Tests.Support

private def property (run : PropertyRun := UP000.run) : Property := {
  run
  runModule := "Formal.Universal.Properties.UP000.Run"
  definitionModule := "Formal.Universal.Properties.UP000.Definition"
  metadataPath := "Formal/Universal/Properties/UP000/metadata.json" }

private def model : Model := {
  moduleName := "Formal.Universal.TxModels.Definitions.TxM023"
  runnable := TxModels.TxM023.runnable }

private def id : CheckId := ⟨"UP-000", 1, "TxM-023"⟩

private def contains (source fragment : String) : Bool := (source.splitOn fragment).length > 1

private def expectError (label : String) (kind : Generator.ErrorKind)
    (result : Except Generator.Error GenerationPlan) : IO Unit := do
  match result with
  | .error error => check label (error.kind == kind)
  | .ok _ => throw (IO.userError s!"FAIL: {label}: generated an unexpected plan")

private def checkPlan (configured : Generator.ConfiguredCheck) (target : TargetDescription) : IO Unit := do
  let plan ← IO.ofExcept ((Generator.generateOne configured target "Generated.UP000").mapError toString)
  let #[job] := plan.jobs | throw (IO.userError "expected one existential job")
  check s!"{target.name}: one property job preserves the model, bound and candidate fallback"
    (job.name == "someAccepted_spend" && job.propertyId == "UP-000" && job.txModelId == some "TxM-023" &&
      job.role == .property && job.expected == .valid && job.applicability.isNone &&
      job.statement == "Formal.Universal.Properties.UP000.statement validScriptContext (accepts 1000000) spend" &&
      job.binding == some configured.context.binding && plan.propertyDefinition == some configured.context.propertyDefinition)
  let some checks := plan.modules.find? (·.name == "Generated.UP000.Checks")
    | throw (IO.userError "missing prepared checks")
  check s!"{target.name}: the property tactic receives the original existential"
    (contains checks.source "unfold Formal.Universal.Properties.UP000.statement\n  verifyUP000")
  let some types := plan.modules.find? (·.name == "Generated.UP000.Types")
    | throw (IO.userError "missing prepared validator")
  let some tx := plan.modules.find? (·.name == "Generated.UP000.Tx")
    | throw (IO.userError "missing prepared context")
  let some handler := target.handlers.find? (·.purpose == some .spend)
    | throw (IO.userError "fixture has no spending handler")
  let some hash := handler.declaredHash
    | throw (IO.userError "fixture has no declared script hash")
  let some raw := PlutusCore.UPLC.ScriptEncoding.Internal.hexStringToString hash.data []
    | throw (IO.userError "fixture has an invalid script hash")
  check s!"{target.name}: the script and own input use the supplied compiled target"
    (contains types.source s!"singleCborEncodedScriptFromHexM {reprStr target.compiledCode}" &&
      contains types.source s!"def targetScriptHash : ByteString := ⟨{reprStr (String.mk raw)}⟩" &&
      contains tx.source "abbrev spend := Formal.Universal.TxModels.TxM023.spend targetScriptHash" &&
      contains types.source "def args (ctx : ScriptContext) : List Term := [toTerm ctx]" &&
      contains types.source "cekExecuteProgram program (args ctx) fuel = .Halt (.VCon Const.Unit)")

private def checkRecordWidth (target : TargetDescription) : IO Unit := do
  let argument := fun (schema : Json) =>
    ({schema, title := none, description := none} : ArgumentDescription)
  let integer := Json.mkObj [("dataType", .str "integer")]
  let ctor := fun (tag : Nat) (fields : Array Json) => Json.mkObj [
    ("dataType", .str "constructor"), ("index", toJson tag), ("fields", .arr fields)]
  let exampleOf := fun (n : Nat) (action : Json) => {target with
    handlers := target.handlers.map fun h => {h with
      datum := some (argument (ctor 6 (Array.replicate n integer)))
      redeemer := some (argument action)}}
  let simple := ctor 17 #[]
  let hints := UP000.run.witnessTags
  let legacy := Preparation.Compatibility.SimpleRecord.hints
  check "UP-000 opts into four fields while the default reader keeps three"
    (hints (exampleOf 3 simple) == legacy (exampleOf 3 simple) &&
      (legacy (exampleOf 4 simple)).isEmpty &&
      hints (exampleOf 4 simple) == #[6, 4, 2, 2, 2, 2, 17] &&
      (hints (exampleOf 5 simple)).isEmpty)
  let four := suggestions (hints (exampleOf 4 integer)).toList
  check "a four-integer record adds one finite example after the common seeds"
    (four.length == TxModels.TxM016.candidates.length + 1 &&
      four.getLast?.any fun p => p.extra == some 1 && p.base.redeemer == .I 0)
  let union := fun cases => Json.mkObj [("anyOf", Json.arr cases)]
  let data := Json.mkObj [("dataType", .str "bytes")]
  let mixed := union #[simple, ctor 2 #[integer], ctor 11 #[data, integer]]
  let target3 := exampleOf 3 mixed
  let target4 := exampleOf 4 mixed
  check "mixed actions preserve their own tags and payloads without changing fieldless hints"
    (hints target3 == #[6, 0, 3, 2, 2, 2, 17, 0, 2, 1, 2, 11, 2, 0, 2] &&
     hints target4 == #[6, 0, 4, 2, 2, 2, 2, 17, 0, 2, 1, 2, 11, 2, 0, 2] &&
     hints {target3 with name := "renamed", compiledCode := ""} == hints target3 &&
     (legacy target3).isEmpty && (Preparation.Compatibility.fieldlessSpendTags target3).isEmpty)
  for bad in [ctor 1 #[Json.null], ctor 1 #[integer, integer, integer], ctor 17 #[data]] do
    check "an unsupported or duplicate branch discards the complete suggestion"
      (hints (exampleOf 3 (union #[simple, bad]))).isEmpty
  let eight := (Array.range 8).map fun n => ctor n #[integer]
  let nine := union (eight.push (ctor 8 #[data]))
  let fieldless := union ((Array.range 9).map fun n => ctor n #[])
  check "only the new formats limit the number of encoded actions"
    (hints (exampleOf 3 fieldless) == legacy (exampleOf 3 fieldless) &&
     hints (exampleOf 4 fieldless) == #[6, 4, 2, 2, 2, 2, 0, 1, 2, 3, 4, 5, 6, 7] &&
     !(hints (exampleOf 3 nine)).isEmpty &&
     hints (exampleOf 3 nine) == hints (exampleOf 3 (union eight)))
  check "an invalid ninth alternative still invalidates the hints"
    (hints (exampleOf 4 (union (eight.push (ctor 8 #[Json.null]))))).isEmpty

def unit : IO Unit := do
  let catalogue ← IO.ofExcept (← Catalogue.load #[property] #[model])
  check "UP-000 has one model and retains its version and evaluator bound"
    (catalogue.checks == #[id] && UP000.run.fuel == 1000000 && UP000.run.applicability.isNone)
  let configured ← IO.ofExcept (catalogue.loadCheck id)
  let metadata ← IO.ofExcept (← PropertyDefinition.readRecord (property).metadataPath)
  let binding := configured.context.binding
  check "the property, model and declared limitations agree with the configured binding"
    (configured.context.propertyDefinition == metadata &&
     metadata.primary? == some (``statement).toString &&
     binding.combinedCheck.propertyId? == some id.propertyId &&
     binding.combinedCheck.definitionVersion? == some id.definitionVersion &&
     binding.combinedCheck.txModelId? == some id.modelId &&
     binding.txModel.id? == some id.modelId && binding.txModel.plutusVersion? == some "v3" &&
     !UP000.run.models[0]!.limitations.isEmpty &&
     (binding.combinedCheck.toJson.getObjVal? "limitations").toOption == some (toJson UP000.run.models[0]!.limitations))
  for old in #["TxM-007", "TxM-008", "TxM-010", "TxM-011", "TxM-016"] do
    check s!"{old}: retired UP-000 binding cannot silently select another model"
      (catalogue.loadCheck { id with modelId := old }).toOption.isNone
  let examples := "Formal/Universal/Workflow/Tests/Projects/"
  let reference ← IO.ofExcept ((← Input.read "Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json"
    "linear_vesting.linear_vesting").mapError toString)
  checkPlan configured reference.target
  for (folder, validator) in #[("vault", "vault.vault"), ("linear-vesting", "linear_vesting.linear_vesting"),
      ("distribution-receipt", "distribution_receipt.distribution_receipt"),
      ("quorum-certificate", "quorum_certificate.quorum_certificate")] do
    let input ← IO.ofExcept ((← Input.read (examples ++ folder ++ "/plutus.json") validator).mapError toString)
    checkPlan configured input.target
  let target := reference.target
  checkRecordWidth target
  let parameter : ArgumentDescription := {
    schema := Json.mkObj [("dataType", .str "integer")], title := none, description := none }
  for unsupported in #[{ target with plutusVersion := "v2" },
      { target with parameters := some #[parameter] },
      { target with handlers := target.handlers.filter (·.purpose != some .spend) }] do
    expectError "a non-V3, unapplied or non-spending target stops before execution" .unsupported
      (Generator.generateOne configured unsupported "Generated.Unsupported")
  for (propId, version, modelId) in [("UP-012", (1 : Int), id.modelId), ("UP-000", 2, id.modelId),
      ("UP-000", 1, "TxM-999")] do
    let malformed ← IO.ofExcept (CombinedCheck.parse (Json.mkObj [
      ("property", Json.mkObj [("id", .str propId), ("definition_version", toJson version)]),
      ("tx_model", .str modelId)]))
    let bad : Generator.ConfiguredCheck := { configured with context := {
      configured.context with binding := { binding with combinedCheck := malformed } } }
    expectError "inconsistent binding identity stops before execution" .invalidPlan
      (Generator.generateOne bad target "Generated.Malformed")
  for invalid in [
      { UP000.run with models := #[{ id := "TxM-999" }] },
      { UP000.run with models := #[{ id := id.modelId }, { id := id.modelId }] },
      { UP000.run with statement := { UP000.run.statement with definition := ``Nat.add } }] do
    check "unknown models, duplicate selections, and mismatched definitions are rejected"
      (← Catalogue.load #[property invalid] #[model]).toOption.isNone
  check "duplicate model exports are rejected" (← Catalogue.load #[property] #[model, model]).toOption.isNone
  ActionWitnesses.run
  IO.println "Declarative UP-000 unit checks passed: one hash-bound model, retained scope and action witnesses."

end Formal.Universal.Properties.UP000.Tests

def main : IO Unit := Formal.Universal.Properties.UP000.Tests.unit
