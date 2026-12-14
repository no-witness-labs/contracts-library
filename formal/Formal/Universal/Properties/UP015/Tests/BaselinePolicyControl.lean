import Formal.Universal.Properties.UP015.Tests.Historical
import Formal.Universal.Properties.UP015.Tests.OrderCounterexamples
import Formal.Universal.TxModels.Definitions.TxM013
import Formal.Universal.Workflow.Declarative.Generator
import Formal.Universal.Workflow.Executor
import Formal.Universal.Workflow.Assessor
import Formal.Universal.Workflow.Tests.Support

namespace Formal.Universal.Properties.UP015.Tests.BaselinePolicyControl

open CardanoLedgerApi.V3 (ScriptContext TxOut)
open PlutusCore.ByteString (ByteString)
open Formal.Universal.TxModels
open Formal.Universal.Workflow Formal.Universal.Workflow.Declarative
open Formal.Universal.Workflow.Tests.Support (check)

private def leaves : Receipt.Leaves :=
  let primary : ByteString := ⟨String.mk (List.replicate 28 'a')⟩
  let secondary : ByteString := ⟨String.mk (List.replicate 28 'b')⟩
  ⟨primary, secondary, primary, secondary, true, []⟩

/-- A singleton receipt family whose Unordered spend pays the secondary key first. -/
def secondaryFirst (targetHash : ByteString) (_ : Unit) : ScriptContext :=
  TxM013.unordered targetHash leaves

/-- Deliberately impose the Indexed action's rule on this family. -/
def outputOrderAllowed (_ : Unit) : List TxOut → Bool :=
  ReceiptOrderPolicy.indexed leaves

private def runControl (model : Model) (checkId targetName compiledCode : String) :
    IO Assessor.PlanAssessment := do
  let modelId := model.runnable.metadata.id
  let property : Property := {
    run := { Historical.run with models := #[⟨modelId, #[]⟩] }
    runModule := "Formal.Universal.Properties.UP015.Run"
    definitionModule := "Formal.Universal.Properties.UP015.OrderPolicy"
    metadataPath := "Formal/Universal/Properties/UP015/metadata.json" }
  let hash ← IO.ofExcept (Preparation.Program.scriptHashHex compiledCode)
  let target : TargetDescription := {
    name := targetName, plutusVersion := "v3", compiledCode
    handlers := #[⟨"spend", some .spend, none, none, some hash⟩]
    parameters := none, definitions := none, compiler := none }
  let plan ← IO.ofExcept ((generate checkId property model target "Generated").mapError toString)
  let execution ← IO.ofExcept (← Executor.run plan {
    leanPath := (← IO.getEnv "LEAN_PATH").getD "", outputRoot := some "output", budgetMs := 300000 })
  let result := Assessor.assessPlan plan execution
  let some directory := execution.directory | throw (IO.userError "missing control evidence")
  IO.println s!"{targetName} evidence: {directory}"
  let manifest ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (directory / "execution.json")))
  let jobs ← IO.ofExcept (manifest.getObjVal? "jobs" >>= Lean.Json.getArr?)
  check "retained jobs identify components and conditional branches" (jobs.size == result.rows.size &&
    (jobs.zip result.rows).all fun (saved, row) =>
      (saved.getObjValAs? String "name").toOption == some row.job.name &&
      (saved.getObjValAs? String "component").toOption == row.job.component &&
      (saved.getObjValAs? Bool "optionalBranch").toOption == some row.job.optionalBranch)
  check s!"{targetName}: complete execution" (execution.state == .completed &&
    execution.problems.isEmpty && execution.retentionErrors.isEmpty && result.problems.isEmpty)
  check s!"{targetName}: the intentionally wrong policy fails"
    (result.status == .fail && result.rows.size == 6 && plan.propertyDefinition.isNone &&
     plan.jobs.all (fun job => job.propertyId == checkId && job.binding.isNone))
  return result

private def checkComponent (result : Assessor.PlanAssessment) (part : String)
    (main witness : Executor.ObservedResult) (claimLabel supportLabel : String) : IO Unit := do
  let rows := result.rows.filter (·.job.component == some part)
  let #[claim, support] := rows | throw (IO.userError s!"missing control obligations for {part}")
  check s!"{part} claim" (claim.evidenceComplete && claim.job.role == .property &&
    claim.observed == some main && claim.label == claimLabel)
  check s!"{part} support" (support.evidenceComplete && support.job.role == .applicability &&
    support.observed == some witness && support.label == supportLabel)
  IO.println s!"{part} {claim.label} / support {support.label}"

def run : IO Unit := do
  let moduleName := (``secondaryFirst).getPrefix.toString
  let modelId := "TxM-baseline-control"
  let runnable := { TxM013.runnable with
    context := ``secondaryFirst
    metadata := { TxM013.metadata with id := modelId, title := "Secondary-first baseline control" } }
  let model : Model := { moduleName, runnable }
  let result ← runControl model "UP-015-baseline-control" "baseline-policy-control" Receipt.compiledCode
  checkComponent result "baseline" .falsified .valid "FAIL" "PASS"
  checkComponent result "permitted" .valid .falsified "NOT APPLICABLE" "NOT APPLICABLE"
  checkComponent result "forbidden" .valid .falsified "NOT APPLICABLE" "NOT APPLICABLE"

/-- Replay each concrete reversal against its deliberately wrong, test-only first-output rule. -/
def runReorderControls : IO Unit := do
  let witnessModule := "Formal.Universal.Properties.UP015.Tests.OrderCounterexamples"
  for (label, original, ctx, code) in
      [("vault-spend", TxM015.runnable, ``OrderCounterexamples.Vault.spend, TxM015.compiledCode),
       ("quorum-rotate", TxM014.runnable, ``OrderCounterexamples.Rotate.rotate, TxM014.compiledCode)] do
    let runnable := { original with context := ctx, metadata := { original.metadata with
      id := s!"TxM-{label}-control"
      title := s!"{label} fixed-first control"
      description := "One accepted spend with two distinct outputs. The test rule forbids its reversal." } }
    let result ← runControl ⟨witnessModule, runnable⟩ s!"UP-015-{label}-control" label code
    checkComponent result "baseline" .valid .valid "PASS" "PASS"
    checkComponent result "permitted" .valid .falsified "NOT APPLICABLE" "NOT APPLICABLE"
    checkComponent result "forbidden" .falsified .valid "FAIL" "PASS"

end Formal.Universal.Properties.UP015.Tests.BaselinePolicyControl
