import Formal.Universal.Properties.UP013.VestingRange.Verify
import Formal.Universal.Properties.UP013.Tests.VestingResidual
import Formal.Universal.Properties.UP013.Tests.SharedActions
import Formal.Universal.Properties.UP013.Tests.CandidateRouting
import Formal.Universal.Properties.UP013.Tests.ExactRange
import Formal.Universal.Properties.UP013.Tests.FundedRecord
import Formal.Universal.Properties.UP013.Tests.Domains
import Formal.Universal.Properties.UP013.Tests.Merged
import Formal.Universal.Properties.Tests.TimedProfiles
import Formal.Universal.Properties.UP013.TimedRange
import Formal.Universal.Properties.UP013.Run
import Formal.Universal.Properties.UP013.Tests.Parity
import Formal.Universal.Workflow.Declarative.Catalogue
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Tests.Support

namespace Formal.Universal.Properties.UP013.Tests

open Lean Formal.Universal.Workflow Formal.Universal.Workflow.Declarative Formal.Universal.Workflow.Tests.Support

private def model : Model :=
  ⟨"Formal.Universal.TxModels.Definitions.TxM024", TxModels.TxM024.runnable⟩

private def id : CheckId := ⟨"UP-013", 1, "TxM-024"⟩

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

private def checkPlan (configured : Generator.ConfiguredCheck) (target : TargetDescription)
    (profiles : Array String) : IO Unit := do
  let plan ← IO.ofExcept ((Generator.generateOne configured target "Generated.UP013").mapError toString)
  let pinned := TxModels.TxM018.admitsVesting target
  let tags := Preparation.Compatibility.SimpleRecord.acceptanceHints SpendingSearch.maxRecordFields target
  check "only the timed search receives numeric hints" (UP013.run.witnessTags target == if pinned then #[] else tags)
  let args := tags.foldl (fun s tag => s ++ " " ++ toString tag) ""
  check "only the ineligible profiles are skipped"
    (plan.skippedComponents == if pinned then #[] else #["claim", "cancel"])
  check "each eligible profile has a claim and its own applicability obligation"
    (plan.jobs.size == 2 * profiles.size && plan.propertyDefinition == some configured.context.propertyDefinition &&
     plan.jobs.all fun job => job.expected == .valid && job.propertyId == id.propertyId &&
       job.txModelId == some id.modelId && job.binding == some configured.context.binding &&
       contains job.scope UP013.run.scope)
  let proofModules := profiles.flatMap fun name =>
    #[s!"Generated.UP013.Applicability_{name}", s!"Generated.UP013.Checks_{name}"]
  check "each profile's support and claim execute separately in the declared order"
    (plan.modules.map (·.name) == #["Generated.UP013.Types", "Generated.UP013.Tx"] ++ proofModules)
  for name in profiles do
    let [mainJob, support] := (plan.jobs.filter (·.component == some name)).toList
      | throw (IO.userError s!"expected a rejection/applicability pair for {name}")
    check s!"{name}: the claim links its own applicability and both use separate modules"
      (mainJob.name == s!"unboundedRange_spend_{name}" && mainJob.role == .property &&
       support.name == mainJob.name ++ "_applies" && support.role == .applicability &&
       support.applicability.isNone && mainJob.moduleName == s!"Generated.UP013.Checks_{name}" &&
       support.moduleName == s!"Generated.UP013.Applicability_{name}" &&
       mainJob.applicability == some { moduleName := support.moduleName, name := support.name })
    let ctx := s!"(spend .{name})"
    check s!"{name}: formulas preserve each premise, evaluator, bound and profile"
      (mainJob.statement == s!"Formal.Universal.Properties.UP013.statement validScriptContext (accepts 1000000) (rejects 1000000) {ctx}" &&
       support.statement == s!"Formal.Universal.Properties.UP013.applicability validScriptContext (accepts 1000000) {ctx}")
    for (job, defn) in [(mainJob, "statement"), (support, "applicability")] do
      let useProof := pinned && name == "shared" && job.role == .property
      let tactic := if useProof then "verifyVestingRange"
        else if name == "timed" then "verifyTimedRange" ++ args
        else "verifyUP013"
      check s!"{job.name} uses its intended proof and the native definition"
        (plan.modules.any fun m => m.name == job.moduleName &&
          contains m.source s!"theorem {job.name} :\n    {job.statement} := by\n  unfold Formal.Universal.Properties.UP013.{defn}\n  {tactic}\n" &&
          contains m.source "import Formal.Universal.Properties.UP013.VestingRange.Verify" == useProof &&
          contains m.source "import Formal.Universal.Properties.UP013.TimedRange" == (name == "timed"))
  let some types := plan.modules.find? (·.name == "Generated.UP013.Types")
    | throw (IO.userError "missing evaluator module")
  let hash ← IO.ofExcept (Preparation.Program.scriptHashHex target.compiledCode)
  let some handler := target.handlers.find? (·.purpose == some .spend)
    | throw (IO.userError "missing spending handler")
  check "the prepared program and blueprint identify the same compiled script"
    (handler.declaredHash == some hash && contains types.source s!"def scriptHashHex : String := {reprStr hash}" &&
     contains types.source s!"def program : Program := singleCborEncodedScriptFromHexM {reprStr target.compiledCode}")
  check "the prepared evaluators match the kernel parity formulas"
    (contains types.source "def args (ctx : ScriptContext) : List Term := [toTerm ctx]" &&
     contains types.source "def accepts (fuel : Nat) (ctx : ScriptContext) : Prop :=\n  cekExecuteProgram program (args ctx) fuel = .Halt (.VCon Const.Unit)" &&
     contains types.source "def rejects (fuel : Nat) (ctx : ScriptContext) : Prop :=\n  Formal.Universal.Support.rejectedWithin program (args ctx) fuel")
  check "the one constructor receives the actual program hash"
    (plan.modules.any fun m => m.name == "Generated.UP013.Tx" &&
      (m.source.splitOn "\n").contains s!"abbrev spend := {model.runnable.context} targetScriptHash")
  check "the plan has no legacy blueprint namespace"
    (plan.modules.all fun m => !contains m.source "Blueprint.UnboundedRange")

def unit : IO Unit := do
  let catalogue ← IO.ofExcept (← Catalogue.load #[property] #[model])
  check "UP-013 registers exactly the merged spending domain" (catalogue.checks == #[id])
  check "the rejection check keeps its original bound and theorem prefix"
    (UP013.run.fuel == 1000000 && UP013.run.theoremPrefix == "unboundedRange")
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
  let configured ← IO.ofExcept (catalogue.loadCheck id)
  let nativeMetadata ← IO.ofExcept (TransactionModel.parse model.runnable.metadata.toJson)
  let binding := configured.context.binding
  check "the binding snapshots the selected model and property version"
    (configured.context.propertyDefinition == metadata && binding.txModel == nativeMetadata &&
     binding.combinedCheck.propertyId? == some id.propertyId &&
     binding.combinedCheck.definitionVersion? == some id.definitionVersion &&
     binding.combinedCheck.txModelId? == some id.modelId)
  let #[selected] := UP013.run.models | throw (IO.userError "expected one model")
  check "all pairing limitations reach the binding"
    (!selected.limitations.isEmpty &&
     (binding.combinedCheck.toJson.getObjVal? "limitations").toOption == some (toJson selected.limitations))
  let vestingProfiles := #["claim", "cancel", "shared"]
  checkPlan configured input.target vestingProfiles
  checkPlan configured { input.target with name := "alias.renamed" } vestingProfiles
  for project in examples do
    checkPlan configured project.target (if project.target == rebuiltVesting.target then vestingProfiles else #["timed"])
  let integer := Json.mkObj [("dataType", .str "integer")]
  let record := fun (n : Nat) => Json.mkObj [
    ("dataType", .str "constructor"), ("index", toJson 3), ("fields", .arr (Array.replicate n integer))]
  let argument := fun schema => ({schema, title := none, description := none} : ArgumentDescription)
  let extended := {vault.target with handlers := vault.target.handlers.map fun h =>
    {h with datum := some (argument (record 4)), redeemer := some (argument (record 1))}}
  check "a payload hint adds timed examples while the standard reader keeps its original bound"
    ((Preparation.Compatibility.SimpleRecord.hints extended).isEmpty &&
      UP013.run.witnessTags extended == #[3, 0, 4, 2, 2, 2, 2, 3, 1, 2])
  checkPlan configured extended #["timed"]
  let raw ← IO.ofExcept ((← Input.read "Formal/Universal/Properties/UP010/Tests/Standalone/Inputs/control.json"
    "output_dependent.output_dependent").mapError toString)
  check "unrestricted Data still gets the complete timed family without schema hints"
    (UP013.run.witnessTags raw.target).isEmpty
  checkPlan configured raw.target #["timed"]
  let some handler := input.target.handlers.find? (·.purpose == some .spend)
    | throw (IO.userError "missing reference spending handler")
  checkPlan configured { input.target with handlers := input.target.handlers.push {handler with purpose := some .mint} } #["timed"]
  checkPlan configured { vault.target with name := input.target.name } #["timed"]
  let parameter : ArgumentDescription := {schema := .null, title := none, description := none}
  for unsupported in #[{input.target with plutusVersion := "v2"},
      {input.target with parameters := some #[parameter]}, {input.target with handlers := #[]}] do
    expectError "incompatible targets stop before execution" .unsupported
      (Generator.generateOne configured unsupported "Generated.Unsupported")
  let altered := {input.target with compiledCode := input.target.compiledCode ++ "00"}
  expectError "broad spending admission still requires valid compiled bytes" .invalidPlan
    (Generator.generateOne configured altered "Generated.Malformed")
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
  let otherMetadata ← IO.ofExcept (TransactionModel.parse TxModels.TxM016.runnable.metadata.toJson)
  let mismatched : Generator.ConfiguredCheck := {configured with
    context := {configured.context with binding := {binding with txModel := otherMetadata}}}
  expectError "another model's metadata cannot replace its binding" .invalidPlan
    (Generator.generateOne mismatched input.target "Generated.Mismatched")
  for historicalId in #["TxM-007", "TxM-008", "TxM-016", "TxM-018", "TxM-023"] do
    check s!"{historicalId} cannot silently run a different domain"
      ((catalogue.loadCheck {id with modelId := historicalId}).toOption.isNone)
  for invalid in [
      { UP013.run with models := #[{ id := "TxM-999" }] },
      { UP013.run with models := #[selected, selected] },
      { UP013.run with statement := { UP013.run.statement with definition := ``Nat.add } }] do
    check "unknown models, duplicate selections, and mismatched definitions are rejected"
      (← Catalogue.load #[property invalid] #[model]).toOption.isNone
  check "duplicate model exports are rejected" (← Catalogue.load #[property] #[model, model]).toOption.isNone
  SharedActions.run
  IO.println "Declarative UP-013 unit checks passed: registration, parity, applicability links, bindings, and admission controls."

end Formal.Universal.Properties.UP013.Tests

def main : IO Unit := Formal.Universal.Properties.UP013.Tests.unit
