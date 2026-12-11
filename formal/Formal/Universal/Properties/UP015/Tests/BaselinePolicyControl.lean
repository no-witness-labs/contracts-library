import Formal.Universal.Properties.UP015.Run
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

def run : IO Unit := do
  let moduleName := (``secondaryFirst).getPrefix.toString
  let modelId := "TxM-baseline-control"
  let runnable := { TxM013.runnable with
    context := ``secondaryFirst
    metadata := { TxM013.metadata with id := modelId, title := "Secondary-first baseline control" } }
  let model : Model := { moduleName, runnable }
  let property : Property := {
    run := { UP015.run with models := #[⟨modelId, #[]⟩] }
    runModule := "Formal.Universal.Properties.UP015.Run"
    definitionModule := "Formal.Universal.Properties.UP015.OrderPolicy"
    metadataPath := "Formal/Universal/Properties/UP015/metadata.json" }
  let hash ← IO.ofExcept (Preparation.Program.scriptHashHex Receipt.compiledCode)
  let target : TargetDescription := {
    name := "baseline-policy-control", plutusVersion := "v3", compiledCode := Receipt.compiledCode
    handlers := #[⟨"spend", some .spend, none, none, some hash⟩]
    parameters := none, definitions := none, compiler := none }
  let plan ← IO.ofExcept ((generate "UP-015-baseline-control" property model target "Generated").mapError toString)
  let execution ← IO.ofExcept (← Executor.run plan {
    leanPath := (← IO.getEnv "LEAN_PATH").getD "", outputRoot := some "output", budgetMs := 300000 })
  let result := Assessor.assessPlan plan execution
  let some directory := execution.directory | throw (IO.userError "missing control evidence")
  IO.println s!"Baseline policy control evidence: {directory}"
  let manifest ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (directory / "execution.json")))
  let jobs ← IO.ofExcept (manifest.getObjVal? "jobs" >>= Lean.Json.getArr?)
  check "retained jobs identify components and conditional branches" (jobs.size == result.rows.size &&
    (jobs.zip result.rows).all fun (saved, row) =>
      (saved.getObjValAs? String "name").toOption == some row.job.name &&
      (saved.getObjValAs? String "component").toOption == row.job.component &&
      (saved.getObjValAs? Bool "optionalBranch").toOption == some row.job.optionalBranch)
  check "completed baseline-control execution" (execution.state == .completed &&
    execution.problems.isEmpty && execution.retentionErrors.isEmpty && result.problems.isEmpty)
  check "an accepted forbidden baseline falsifies v2" (result.status == .fail && result.rows.size == 6)
  for (part, main, witness, status) in
      [("baseline", Executor.ObservedResult.falsified, .valid, "FAIL"),
       ("permitted", .valid, .falsified, "NOT APPLICABLE"),
       ("forbidden", .valid, .falsified, "NOT APPLICABLE")] do
    let rows := result.rows.filter (·.job.component == some part)
    let #[claim, support] := rows | throw (IO.userError s!"missing control obligations for {part}")
    check s!"{part} claim" (claim.evidenceComplete && claim.job.role == .property &&
      claim.observed == some main && claim.label == status)
    check s!"{part} support" (support.evidenceComplete && support.job.role == .applicability &&
      support.observed == some witness && support.label == (if part == "baseline" then "PASS" else "NOT APPLICABLE"))
    IO.println s!"{part} {claim.label} / support {support.label}"

end Formal.Universal.Properties.UP015.Tests.BaselinePolicyControl
