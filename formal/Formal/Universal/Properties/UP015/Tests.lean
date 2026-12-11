import Formal.Universal.Properties.UP015.Tests.Domains
import Formal.Universal.Properties.UP015.Run
import Formal.Universal.Properties.UP015.Tests.Controls
import Formal.Universal.Properties.UP015.Tests.BaselinePolicyControl
import Formal.Universal.Properties.UP012.Run
import Formal.Universal.TxModels.Definitions.TxM007
import Formal.Universal.TxModels.Definitions.TxM012
import Formal.Universal.TxModels.Definitions.TxM013
import Formal.Universal.TxModels.Definitions.TxM014
import Formal.Universal.TxModels.Definitions.TxM015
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
  ⟨"Formal.Universal.TxModels.Definitions.TxM013", TxModels.TxM013.runnable⟩,
  ⟨"Formal.Universal.TxModels.Definitions.TxM014", TxModels.TxM014.runnable⟩,
  ⟨"Formal.Universal.TxModels.Definitions.TxM015", TxModels.TxM015.runnable⟩]

private def property : Property := {
  run := UP015.run
  runModule := "Formal.Universal.Properties.UP015.Run"
  definitionModule := "Formal.Universal.Properties.UP015.Definition"
  metadataPath := "Formal/Universal/Properties/UP015/metadata.json" }

private def id : CheckId := { propertyId := "UP-015", definitionVersion := 2, modelId := "TxM-007" }
private def fixture := "Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json"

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

-- The empty output list fails the nonempty-output predicate. Another list witnesses it.
example (hash : PlutusCore.ByteString.ByteString) :
    OrderPolicy.baselineWitnessWithCandidate [] (fun _ => true)
      (fun ctx => ctx.scriptContextTxInfo.txInfoOutputs ≠ []) (TxModels.TxM015.spend hash) :=
  Or.inr ⟨TxModels.TxM015.orderWitness, rfl, by intro empty; cases empty⟩

example (hash : PlutusCore.ByteString.ByteString) :
    ¬ OrderPolicy.baselineWitnessWithCandidate TxModels.TxM015.orderWitness
      (fun _ => true) (fun _ => False) (TxModels.TxM015.spend hash) := by
  rw [OrderPolicy.baselineWitnessWithCandidate_iff]
  simp [OrderPolicy.baselineWitness]

private def rawHash (hex : String) : IO PlutusCore.ByteString.ByteString := do
  let some hashBytes := PlutusCore.UPLC.ScriptEncoding.Internal.hexStringToString hex.data []
    | throw (IO.userError "invalid script hash")
  return ⟨String.mk hashBytes⟩

private def evaluator (code : String) :
    IO (CardanoLedgerApi.V3.ScriptContext → Option PlutusCore.UPLC.CekMachine.State) := do
  let .Program _ body ← IO.ofExcept (PlutusCore.UPLC.ScriptEncoding.Internal.singleCborEncodedScriptFromHex? code)
  return fun ctx =>
    let term := PlutusCore.UPLC.CekMachine.applyParams body [CardanoLedgerApi.IsData.Class.toTerm ctx]
    Formal.Universal.Support.runFor (PlutusCore.UPLC.CekMachine.initialState term) UP015.run.fuel

private def receiptExecutions (code hashHex : String) : IO Unit := do
  let hash ← rawHash hashHex
  let run ← evaluator code
  let primary : PlutusCore.ByteString.ByteString := ⟨String.mk (List.replicate 28 'a')⟩
  let secondary : PlutusCore.ByteString.ByteString := ⟨String.mk (List.replicate 28 'b')⟩
  let leaves : TxModels.Receipt.Leaves := {
    primary, secondary, paidPrimary := primary, paidSecondary := secondary,
    secondaryFirst := false, signers := [] }
  for (action, makeContext, preserves) in
      [("Indexed", TxModels.TxM012.indexed, false), ("Unordered", TxModels.TxM013.unordered, true)] do
    let ctx := makeContext hash leaves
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

private def componentPairs (plan : GenerationPlan) (action : String) (policy : Lean.Name)
    (binding : CheckBinding) : IO Unit := do
  let conditions := "validScriptContext (accepts 1000000)"
  check s!"{action}: generate three named properties with their own supports" (plan.jobs.size == 6)
  for component in #["baseline", "permitted", "forbidden"] do
    let name := s!"orderPolicy_{action}_{component}"
    let some main := plan.jobs.find? (·.name == name) | throw (IO.userError s!"missing {name}")
    let some support := plan.jobs.find? (·.name == name ++ "_applies")
      | throw (IO.userError s!"missing support for {name}")
    check s!"{action} {component}: independently linked and bound"
      (main.role == .property && support.role == .applicability &&
       main.component == some component && support.component == main.component &&
       main.optionalBranch == (component != "baseline") &&
       main.applicability == some ⟨support.moduleName, support.name⟩ &&
       main.binding == some binding && support.binding == main.binding)
    let candidate := (``TxModels.TxM015.orderWitness).toString
    let (expectedMain, expectedSupport) := if component == "baseline" then
      let witness := if action == "spend" then s!"{``OrderPolicy.baselineWitnessWithCandidate} {candidate}"
        else (``OrderPolicy.baselineWitness).toString
      (s!"{``OrderPolicy.baseline} {policy} {conditions} {action}", s!"{witness} {conditions} {action}")
    else
      let flag := if component == "permitted" then "true" else "false"
      let args := s!"{``reversal} {policy} {flag} {conditions}"
      let witness := if action == "spend" && component == "permitted" then
        s!"{``OrderPolicy.applicabilityWithCandidate} {candidate}"
      else (``OrderPolicy.applicability).toString
      (s!"{``OrderPolicy.reorderBranch} {args} (rejects 1000000) {action}", s!"{witness} {args} {action}")
    check s!"{action} {component}: generate the exact policy and support formulas"
      (main.statement == expectedMain && support.statement == expectedSupport)

private def pinnedTarget (name program expectedHash : String) : IO TargetDescription := do
  let hash ← IO.ofExcept (Preparation.Program.scriptHashHex program)
  check s!"{name}: pin matches the frozen Aiken project" (hash == expectedHash)
  return {
    name, plutusVersion := "v3", compiledCode := program
    handlers := #[⟨"spend", some .spend, none, none, some hash⟩]
    parameters := none, definitions := none, compiler := none }

private def pinnedPlan (catalogue : Catalogue) (target : TargetDescription) (otherProgram : String)
    (modelId action : String) (policy : Lean.Name) : IO Unit := do
  let configured ← IO.ofExcept (catalogue.loadCheck { id with modelId })
  let plan ← IO.ofExcept ((Generator.generateOne configured target "Generated.Pinned").mapError toString)
  componentPairs plan action policy configured.context.binding
  check s!"{action}: generated context binds the selected target hash"
    (plan.modules.any fun m => m.name == "Generated.Pinned.Tx" &&
      (m.source.splitOn s!".{action} targetScriptHash").length == 2)
  let otherHash ← IO.ofExcept (Preparation.Program.scriptHashHex otherProgram)
  let other := { target with
    compiledCode := otherProgram
    handlers := target.handlers.map fun handler => { handler with declaredHash := some otherHash } }
  match Generator.generateOne configured other "Generated.Other" with
  | .error e =>
    check s!"{action}: reject different code with the same target name"
      (e.kind == .unsupported && e.message.endsWith "requires an admitted pinned V3 spending program")
  | .ok _ => throw (IO.userError s!"{action}: unpinned program admitted")

private def receiptPlans (catalogue : Catalogue) (otherProgram : String) : IO Unit := do
  let hash := "49b1db9baa9f895aea2a9a8b1a7bf4cfc2babef3b4a2e99ca62b35c8"
  let receipt ← pinnedTarget "distribution_receipt.distribution_receipt" TxModels.Receipt.compiledCode hash
  receiptExecutions receipt.compiledCode hash
  for (modelId, action, policy) in [
      ("TxM-012", "indexed", ``TxModels.TxM012.outputOrderAllowed),
      ("TxM-013", "unordered", ``TxModels.TxM013.outputOrderAllowed)] do
    pinnedPlan catalogue receipt otherProgram modelId action policy

example (p : TxModels.TxM014.Leaves) (outputs : List CardanoLedgerApi.V3.TxOut) :
    TxModels.TxM014.outputOrderAllowed p outputs = true := rfl

private def rotateChecks (catalogue : Catalogue) : IO Unit := do
  let hex := "21b20a4aeeea7adf5ebf045476c3067a7490681837f34061dabc6c27"
  let target ← pinnedTarget "quorum_certificate.quorum_certificate" TxModels.TxM014.compiledCode hex
  pinnedPlan catalogue target TxModels.Receipt.compiledCode "TxM-014" "rotate" ``TxModels.TxM014.outputOrderAllowed
  let hash ← rawHash hex
  let run ← evaluator target.compiledCode
  let key (n : Nat) : PlutusCore.ByteString.ByteString := ⟨String.mk (List.replicate 28 (Char.ofNat n))⟩
  let committee (middle : PlutusCore.ByteString.ByteString) : PlutusCore.Data.Data :=
    .Constr 0 [.B (key 3), .B middle, .B (key 5)]
  let redeemer : PlutusCore.Data.Data := .Constr 2 [.B (key 4), .B (key 6)]
  for (middle, shouldAccept) in [(key 6, true), (key 4, false)] do
    let leaves : TxModels.TxM014.Leaves := {
      successorFirst := key 3, successorSecond := middle, successorThird := key 5,
      payoutKey := key 8, continuationAda := 2200000, payoutFirst := false }
    let ctx := TxModels.TxM014.rotate hash leaves
    let reversed := UP015.reverseOutputs ctx
    let [own] := ctx.scriptContextTxInfo.txInfoInputs | throw (IO.userError "Rotate: expected one input")
    let native := TxModels.TxBuilder.toScript hash (TxModels.TxBuilder.ada 5200000) (committee (key 4))
    check "Rotate: pin own input, action, datum, and four distinct signers"
      (own.txInInfoResolved == native &&
       ctx.scriptContextScriptInfo == .SpendingScript own.txInInfoOutRef (some (committee (key 4))) &&
       ctx.scriptContextRedeemer == redeemer &&
       ctx.scriptContextTxInfo.txInfoRedeemers == [(.Spending own.txInInfoOutRef, redeemer)] &&
       ctx.scriptContextTxInfo.txInfoSignatories == [key 3, key 4, key 5, key 6])
    check "Rotate: preserve the successor and the balanced payout in both orders"
      (ctx.scriptContextTxInfo.txInfoFee == 200000 && ctx.scriptContextTxInfo.txInfoOutputs ==
        [TxModels.TxBuilder.toScript hash (TxModels.TxBuilder.ada 2200000) (committee middle),
         TxModels.TxBuilder.toKey (key 8) (TxModels.TxBuilder.ada 2800000)] &&
       reversed == TxModels.TxM014.rotate hash {leaves with payoutFirst := true} &&
       reversed.scriptContextTxInfo.txInfoOutputs != ctx.scriptContextTxInfo.txInfoOutputs)
    for candidate in [ctx, reversed] do
      check "Rotate: original and reversed contexts meet the model validity predicate"
        (CardanoLedgerApi.V3.validScriptContext candidate)
      match run candidate with
      | some (.Halt (.VCon .Unit)) => check "Rotate: only the correct successor accepts" shouldAccept
      | some .Error => check "Rotate: incorrect successor explicitly rejects" (!shouldAccept)
      | _ => throw (IO.userError "Rotate: expected a terminal unit or explicit error")

def unit : IO Unit := do
  let reviewed ← IO.ofExcept (← CombinedCheck.read "Formal/Universal/Properties/UP015/Tests/Expected/combined-checks.json")
  let [expected] := reviewed.toList | throw (IO.userError "missing reviewed combination fixture")
  let catalogue ← IO.ofExcept (← Catalogue.load #[property] models)
  check "UP-015 registers using only its property-owned declaration"
    (catalogue.checks == #[id, {id with modelId := "TxM-012"}, {id with modelId := "TxM-013"},
      {id with modelId := "TxM-014"}, {id with modelId := "TxM-015"}])
  let configured ← IO.ofExcept (catalogue.loadCheck id)
  let previous ← IO.ofExcept (← Formal.Universal.Workflow.Tests.Legacy.Candidates.Catalogue.loadCheck "UP-015" 1 "TxM-007")
  let input ← IO.ofExcept ((← Input.read fixture "linear_vesting.linear_vesting").mapError toString)
  let generated ← IO.ofExcept ((Generator.generateOne configured input.target "Generated.UP015").mapError toString)
  let old ← IO.ofExcept ((Generator.generateOne previous input.target "Generated.UP015").mapError toString)
  check "legacy Claim retains the v1 identity, limitations and raw reversal claim"
    (previous.context.binding.combinedCheck == expected &&
     old.jobs.map (·.name) == #["reverseOutputs_claim", "reverseOutputs_claim_applies"] &&
     old.jobs[0]?.any (·.statement.startsWith "Formal.Universal.Properties.UP015.statement "))
  componentPairs generated "claim" ``TxModels.TxM007.outputOrderAllowed configured.context.binding
  check "the model's existing context builder is imported automatically"
    (generated.modules.any fun source => source.name.endsWith ".Tx" &&
      (source.source.splitOn "abbrev claim := Formal.Universal.TxModels.TxM007.claim").length == 2)
  let vaultFixture := "Formal/Universal/Workflow/Tests/UP001/Inputs/plutus.json"
  let vault ← IO.ofExcept ((← Input.read vaultFixture "vault.vault").mapError toString)
  let buggy ← IO.ofExcept ((← Input.read vaultFixture "vault_buggy.vault_buggy").mapError toString)
  pinnedPlan catalogue vault.target buggy.target.compiledCode "TxM-015" "spend" ``TxModels.TxM015.outputOrderAllowed
  receiptPlans catalogue vault.target.compiledCode
  rotateChecks catalogue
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
    (together.checks == #[{ id with propertyId := "UP-012", definitionVersion := 1 }] ++ catalogue.checks)
  let source ← IO.FS.readFile "Formal/Universal/Properties/UP015/Run.lean"
  check "the property run file needs no direct model imports"
    (!(source.splitOn "\n").any (·.startsWith "import Formal.Universal.TxModels.Definitions."))
  IO.println "Declarative UP-015 unit checks passed: versioned registration, component bindings, resolved targets and frozen validator controls."

def negativeControl : IO Unit := do
  let input ← IO.ofExcept ((← Input.read fixture "linear_vesting.linear_vesting").mapError toString)
  let control : Property := {
    property with
    run := { UP015.run with
      components := fun _ => #[]
      applicability := some ⟨``applicability, #["validScriptContext", "(accepts {fuel})"]⟩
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
  | ["--baseline-policy-control"] => Formal.Universal.Properties.UP015.Tests.BaselinePolicyControl.run
  | ["--reorder-policy-controls"] => Formal.Universal.Properties.UP015.Tests.BaselinePolicyControl.runReorderControls
  | _ => throw (IO.userError "Usage: UP015/Tests.lean --unit|--negative-control|--baseline-policy-control|--reorder-policy-controls")
