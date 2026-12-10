import Formal.Universal.Properties.UP015.Tests.Domains
import Formal.Universal.Properties.UP015.Run
import Formal.Universal.Properties.UP015.Tests.Controls
import Formal.Universal.Properties.UP012.Run
import Formal.Universal.TxModels.Definitions.TxM007
import Formal.Universal.TxModels.Definitions.TxM012
import Formal.Universal.TxModels.Definitions.TxM013
import Formal.Universal.Workflow.Declarative.Catalogue
import Formal.Universal.Workflow.Executor
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Tests.Legacy.Reporter
import Formal.Universal.Workflow.Tests.Support
import Formal.Universal.Workflow.Tests.Legacy.Candidates.Catalogue

namespace Formal.Universal.Properties.UP015.Tests

open Lean Formal.Universal.Workflow Formal.Universal.Workflow.Declarative Formal.Universal.Workflow.Tests.Support

private def model : Model := {
  moduleName := "Formal.Universal.TxModels.Definitions.TxM007"
  runnable := TxModels.TxM007.runnable }

private def models : Array Model := #[model,
  ⟨"Formal.Universal.TxModels.Definitions.TxM012", TxModels.TxM012.runnable⟩,
  ⟨"Formal.Universal.TxModels.Definitions.TxM013", TxModels.TxM013.runnable⟩]

private def property : Property := {
  run := UP015.run
  runModule := "Formal.Universal.Properties.UP015.Run"
  definitionModule := "Formal.Universal.Properties.UP015.Definition"
  metadataPath := "Formal/Universal/Properties/UP015/metadata.json" }

private def id : CheckId := { propertyId := "UP-015", definitionVersion := 1, modelId := "TxM-007" }
private def fixture := "Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json"

private def normalize (text : String) : String :=
  String.intercalate " " ((text.replace "1000000" "ledgerFuel").splitOn " "
    |>.filter (!·.isEmpty))

example {A : Type} (accepts : Nat → CardanoLedgerApi.V3.ScriptContext → Prop)
    (context : A → CardanoLedgerApi.V3.ScriptContext) :
    statement CardanoLedgerApi.V3.validScriptContext (accepts 1000000) context ↔
      statement CardanoLedgerApi.V3.validScriptContext
        (accepts Formal.Universal.Support.ledgerFuel) context := Iff.rfl

example {A : Type} (accepts : Nat → CardanoLedgerApi.V3.ScriptContext → Prop)
    (context : A → CardanoLedgerApi.V3.ScriptContext) :
    applicability CardanoLedgerApi.V3.validScriptContext (accepts 1000000) context ↔
      applicability CardanoLedgerApi.V3.validScriptContext
        (accepts Formal.Universal.Support.ledgerFuel) context := Iff.rfl

private def receiptExecutions (code hashHex : String) : IO Unit := do
  let some hashBytes := PlutusCore.UPLC.ScriptEncoding.Internal.hexStringToString hashHex.data []
    | throw (IO.userError "invalid receipt hash")
  let .Program _ body ← IO.ofExcept (PlutusCore.UPLC.ScriptEncoding.Internal.singleCborEncodedScriptFromHex? code)
  let primary : PlutusCore.ByteString.ByteString := ⟨String.mk (List.replicate 28 'a')⟩
  let secondary : PlutusCore.ByteString.ByteString := ⟨String.mk (List.replicate 28 'b')⟩
  let leaves : TxModels.Receipt.Leaves := {
    primary, secondary, paidPrimary := primary, paidSecondary := secondary,
    secondaryFirst := false, signers := [] }
  let run (ctx : CardanoLedgerApi.V3.ScriptContext) :=
    let term := PlutusCore.UPLC.CekMachine.applyParams body [CardanoLedgerApi.IsData.Class.toTerm ctx]
    Formal.Universal.Support.runFor (PlutusCore.UPLC.CekMachine.initialState term) UP015.run.fuel
  for (action, makeContext, preserves) in
      [("Indexed", TxModels.TxM012.indexed, false), ("Unordered", TxModels.TxM013.unordered, true)] do
    let ctx := makeContext ⟨String.mk hashBytes⟩ leaves
    let changed := UP015.reverseOutputs ctx
    check s!"{action}: both contexts are valid and reversal changes the output list"
      (CardanoLedgerApi.V3.validScriptContext ctx && CardanoLedgerApi.V3.validScriptContext changed &&
       ctx.scriptContextTxInfo.txInfoOutputs != changed.scriptContextTxInfo.txInfoOutputs)
    let some (.Halt (.VCon .Unit)) := run ctx
      | throw (IO.userError s!"{action}: expected unit on the original spend")
    match run changed with
    | some (.Halt (.VCon .Unit)) => check s!"{action}: reversed spend accepted" preserves
    | some .Error => check s!"{action}: reversed spend explicitly rejected" (!preserves)
    | _ => throw (IO.userError s!"{action}: unexpected reversed spend outcome")

private def receiptPlans (catalogue : Catalogue) (otherProgram : String) : IO Unit := do
  let program := TxModels.Receipt.compiledCode
  let hash ← IO.ofExcept (Preparation.Program.scriptHashHex program)
  check "the admitted receipt matches the frozen Aiken project"
    (hash == "49b1db9baa9f895aea2a9a8b1a7bf4cfc2babef3b4a2e99ca62b35c8")
  receiptExecutions program hash
  let receipt : TargetDescription := {
    name := "distribution_receipt.distribution_receipt", plutusVersion := "v3", compiledCode := program
    handlers := #[⟨"spend", some .spend, none, none, some hash⟩]
    parameters := none, definitions := none, compiler := none }
  for (modelId, action) in [("TxM-012", "indexed"), ("TxM-013", "unordered")] do
    let configured ← IO.ofExcept (catalogue.loadCheck { id with modelId })
    let plan ← IO.ofExcept ((Generator.generateOne configured receipt "Generated.Receipt").mapError toString)
    let #[main, applies] := plan.jobs | throw (IO.userError s!"{action}: expected two obligations")
    check s!"{action}: property and nonidentity applicability keep their selected binding"
      (main.name == "reverseOutputs_" ++ action && main.role == .property &&
       applies.name == main.name ++ "_applies" && applies.role == .applicability &&
       main.applicability == some ⟨applies.moduleName, applies.name⟩ &&
       plan.jobs.all (·.binding == some configured.context.binding))
    check s!"{action}: generated context binds the selected target hash"
      (plan.modules.any fun m => m.name == "Generated.Receipt.Tx" &&
        (m.source.splitOn s!".{action} targetScriptHash").length == 2)
    match Generator.generateOne configured { receipt with compiledCode := otherProgram } "Generated.Other" with
    | .error e =>
      check s!"{action}: reject different code with the same target name"
        (e.kind == .unsupported && e.message.endsWith "requires an admitted pinned V3 spending program")
    | .ok _ => throw (IO.userError s!"{action}: unpinned program admitted")

def unit : IO Unit := do
  let reviewed ← IO.ofExcept (← CombinedCheck.read "Formal/Universal/Properties/UP015/Tests/Expected/combined-checks.json")
  let [expected] := reviewed.toList | throw (IO.userError "missing reviewed combination fixture")
  let catalogue ← IO.ofExcept (← Catalogue.load #[property] models)
  check "UP-015 registers using only its property-owned declaration" (catalogue.checks == #[id, { id with modelId := "TxM-012" }, { id with modelId := "TxM-013" }])
  let configured ← IO.ofExcept (catalogue.loadCheck id)
  check "the full reviewed property/model limitations are preserved"
    (configured.context.binding.combinedCheck == expected)
  let previous ← IO.ofExcept (← Formal.Universal.Workflow.Tests.Legacy.Candidates.Catalogue.loadCheck "UP-015" 1 "TxM-007")
  let input ← IO.ofExcept ((← Input.read fixture "linear_vesting.linear_vesting").mapError toString)
  let generated ← IO.ofExcept ((Generator.generateOne configured input.target "Generated.UP015").mapError toString)
  let old ← IO.ofExcept ((Generator.generateOne previous input.target "Generated.UP015").mapError toString)
  check "the same two obligations, definitions, expectations, models, and support links remain"
    (generated.jobs.size == 2 && generated.jobs.size == old.jobs.size &&
     (generated.jobs.zip old.jobs).all fun (current, prior) =>
       current.name == prior.name && normalize current.statement == normalize prior.statement &&
       current.role == prior.role && current.expected == prior.expected &&
       current.txModelId == prior.txModelId && current.applicability == prior.applicability)
  check "both obligations retain the exact selected binding"
    (generated.jobs.all (·.binding == some configured.context.binding))
  check "the model's existing context builder is imported automatically"
    (generated.modules.any fun source => source.name.endsWith ".Tx" &&
      (source.source.splitOn "abbrev claim := Formal.Universal.TxModels.TxM007.claim").length == 2)
  let vault ← IO.ofExcept ((← Input.read "Formal/Universal/Workflow/Tests/UP001/Inputs/plutus.json" "vault.vault").mapError toString)
  receiptPlans catalogue vault.target.compiledCode
  match Generator.generateOne configured vault.target "Generated.Unsupported" with
  | .error error => check "the existing model admission boundary remains" (error.kind == .unsupported)
  | .ok _ => throw (IO.userError "UP-015 admitted the unsupported vault/model combination")
  let other : Property := {
    run := { UP012.run with models := UP012.run.models.filter (·.id == "TxM-007") }
    runModule := "Formal.Universal.Properties.UP012.Run"
    definitionModule := "Formal.Universal.Properties.UP012.Definition"
    metadataPath := "Formal/Universal/Properties/UP012/metadata.json" }
  let together ← IO.ofExcept (← Catalogue.load #[other, property] models)
  check "different property signatures share the same model and generic catalogue"
    (together.checks == #[{ id with propertyId := "UP-012" }] ++ catalogue.checks)
  let source ← IO.FS.readFile "Formal/Universal/Properties/UP015/Run.lean"
  check "the property run file needs no direct model imports"
    (!(source.splitOn "\n").any (·.startsWith "import Formal.Universal.TxModels.Definitions."))
  IO.println "Declarative UP-015 unit checks passed: automatic registration, formula parity, scope, and shared-model selection."

def negativeControl : IO Unit := do
  let input ← IO.ofExcept ((← Input.read fixture "linear_vesting.linear_vesting").mapError toString)
  let control : Property := {
    property with
    run := { UP015.run with
      statement := {
        definition := ``Controls.rejectAfterReverse
        arguments := #["validScriptContext", "(accepts {fuel})", "(rejects {fuel})"] }
      theoremPrefix := "control_reverseOutputs"
      scope := "TEST ONLY: counterfactual rejection after the Claim output reversal. " ++
        "Preserve the model, validity premises, nonidentity applicability, and 1,000,000-step bound." }
    definitionModule := "Formal.Universal.Properties.UP015.Tests.Controls" }
  let plan ← IO.ofExcept ((generate "UP-015-rejection-control" control model input.target "Generated.Control").mapError toString)
  let execution ← IO.ofExcept (← Executor.run plan {
    leanPath := (← IO.getEnv "LEAN_PATH").getD ""
    outputRoot := some "output"
    budgetMs := 300000 })
  let report := Formal.Universal.Workflow.Tests.Legacy.Reporter.build plan execution
  let some directory := execution.directory | throw (IO.userError "missing control evidence")
  IO.FS.writeFile (directory / "input.json") input.sourceText
  report.write directory
  IO.print report.text
  IO.println s!"Control report: {directory / "report.json"}"
  check "the counterfactual completes with FAIL and no execution problems"
    (execution.state == .completed && execution.problems.isEmpty && report.status == .fail)
  check "the control retains no official property/binding claim"
    (report.propertyDefinition.isNone && report.rows.all (·.job.binding.isNone))
  check "the control contains both required observations" (report.rows.size == 2)
  for row in report.rows do
    if row.job.role == .property then
      check "counterfactual rejection is Falsified/FAIL"
        (row.observed == some .falsified && row.status == .fail)
    else
      check "nonidentity applicability remains Valid/PASS"
        (row.observed == some .valid && row.status == .pass)
  IO.println "Declarative UP-015 negative control passed (the property failure is intentional)."

end Formal.Universal.Properties.UP015.Tests

def main (args : List String) : IO Unit := do
  match args with
  | [] | ["--unit"] => Formal.Universal.Properties.UP015.Tests.unit
  | ["--negative-control"] => Formal.Universal.Properties.UP015.Tests.negativeControl
  | _ => throw (IO.userError "Usage: UP015/Tests.lean --unit|--negative-control")
