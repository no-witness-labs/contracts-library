import Formal.Universal.Properties.UP012.Tests.ReceiptSigners
import Formal.Universal.Properties.UP012.Tests.SignerComparison
import Formal.Universal.Properties.UP012.Tests.SplitApprovals
import Formal.Universal.Properties.UP012.Tests.SplitWorkflow
import Formal.Universal.Properties.UP012.Tests.SplitControl
import Formal.Universal.Properties.UP012.Tests.Domains
import Formal.Universal.Properties.UP012.Tests.SharedActions
import Formal.Universal.Properties.UP012.Run
import Formal.Universal.Properties.UP012.Tests.Historical
import Formal.Universal.Properties.UP012.Tests.Merged
import Formal.Universal.Properties.Tests.TimedProfiles
import Formal.Universal.TxModels.Definitions.TxM024
import Formal.Universal.TxModels.Definitions.TxM007
import Formal.Universal.TxModels.Definitions.TxM008
import Formal.Universal.TxModels.Definitions.TxM009
import Formal.Universal.TxModels.Definitions.TxM016
import Formal.Universal.Workflow.Declarative.Catalogue
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Tests.UP012.Profile
import Formal.Universal.Workflow.Tests.Support
import Formal.Universal.Workflow.Tests.Legacy.Candidates.Catalogue

namespace Formal.Universal.Properties.UP012.Tests

open Lean Formal.Universal.Workflow Formal.Universal.Workflow.Declarative Formal.Universal.Workflow.Tests.Support

private def historicalModels : Array Model := #[
  { moduleName := "Formal.Universal.TxModels.Definitions.TxM007", runnable := TxModels.TxM007.runnable },
  { moduleName := "Formal.Universal.TxModels.Definitions.TxM008", runnable := TxModels.TxM008.runnable },
  { moduleName := "Formal.Universal.TxModels.Definitions.TxM009", runnable := TxModels.TxM009.runnable },
  { moduleName := "Formal.Universal.TxModels.Definitions.TxM016", runnable := TxModels.TxM016.runnable }]

private def property (run : PropertyRun) : Property := {
  run
  runModule := "Formal.Universal.Properties.UP012.Run"
  definitionModule := "Formal.Universal.Properties.UP012.Definition"
  metadataPath := "Formal/Universal/Properties/UP012/metadata.json" }

private def modelUse (id : String) : ModelUse :=
  (Historical.run.models.find? (·.id == id)).getD { id }

private def normalize (statement : String) : String :=
  String.intercalate " " ((statement.replace "1000000" "ledgerFuel").splitOn " "
    |>.filter (!·.isEmpty))

-- The generated literal bound and the existing bound are definitionally identical.
example {A : Type} (accepts rejects : Nat → CardanoLedgerApi.V3.ScriptContext → Prop)
    (context : A → CardanoLedgerApi.V3.ScriptContext) :
    statement CardanoLedgerApi.V3.validScriptContext (accepts 1000000) (rejects 1000000) context ↔
      statement CardanoLedgerApi.V3.validScriptContext (accepts Formal.Universal.Support.ledgerFuel)
        (rejects Formal.Universal.Support.ledgerFuel) context := Iff.rfl

private def checkHistoricalRegistration : IO Unit := do
  let catalogue ← IO.ofExcept (← Catalogue.load #[property Historical.run] historicalModels)
  check "historical UP-012 retains the three specialised bindings alongside TxM-016"
    (catalogue.checks.map (·.modelId) == #["TxM-007", "TxM-008", "TxM-009", "TxM-016"])
  let id : CheckId := ⟨"UP-012", 1, "TxM-016"⟩
  let configured ← IO.ofExcept (catalogue.loadCheck id)
  let projects := "Formal/Universal/Workflow/Tests/Projects/"
  for (folder, selector) in [("vault", "vault.vault"), ("linear-vesting", "linear_vesting.linear_vesting"),
      ("distribution-receipt", "distribution_receipt.distribution_receipt"),
      ("quorum-certificate", "quorum_certificate.quorum_certificate")] do
    let input ← IO.ofExcept ((← Input.read (projects ++ folder ++ "/plutus.json") selector).mapError toString)
    discard <| SplitWorkflow.compare input.target
    let plan ← IO.ofExcept ((Generator.generateOne configured input.target "Generated.Shared").mapError toString)
    let #[main, support] := plan.jobs | throw (IO.userError "expected one main and one applicability job")
    check s!"{selector}: both jobs retain the registered formulas, bound and binding"
      (main.statement == s!"{``statement} validScriptContext (accepts 1000000) (rejects 1000000) spend" &&
       support.statement == s!"{``applicability} validScriptContext (accepts 1000000) spend" &&
       main.name == "dropSigner_spend" && support.name == "dropSigner_spend_applies" &&
       main.role == .property && support.role == .applicability &&
       main.applicability == some ⟨support.moduleName, support.name⟩ && support.applicability.isNone &&
       plan.jobs.all fun job => job.propertyId == id.propertyId && job.txModelId == some id.modelId &&
         job.binding == some configured.context.binding && job.expected == .valid)
    let some checks := plan.modules.find? (·.name == "Generated.Shared.Checks")
      | throw (IO.userError "missing shared declarations")
    check s!"{selector}: both obligations use the registered proof tactic"
      ((checks.source.splitOn "\n  verifyUP012\n").length == 3)
    let some tx := plan.modules.find? (·.name == "Generated.Shared.Tx")
      | throw (IO.userError "missing shared transaction model")
    check s!"{selector}: shared spending input binds the supplied script hash"
      ((tx.source.splitOn "abbrev spend := Formal.Universal.TxModels.TxM016.spend targetScriptHash").length == 2)
    let some types := plan.modules.find? (·.name == "Generated.Shared.Types")
      | throw (IO.userError "missing compiled program")
    check s!"{selector}: both jobs use the exact frozen validator"
      ((types.source.splitOn (reprStr input.target.compiledCode)).length == 2)

private def checkProfiles (configured : Generator.ConfiguredCheck) (target : TargetDescription)
    (expected : Array String) : IO Unit := do
  let plan ← IO.ofExcept ((Generator.generateOne configured target "Generated.Merged").mapError toString)
  let profiles := #["claim", "cancel", "keyDatum"]
  let excluded := profiles.filter fun profile => !expected.contains profile
  let modules := expected.flatMap fun profile =>
    #[s!"Generated.Merged.Applicability_{profile}", s!"Generated.Merged.Checks_{profile}"]
  check s!"{target.name} selects exactly the eligible profiles and records exclusions"
    (plan.skippedComponents == excluded && plan.notes.size == 1 + excluded.size &&
     plan.jobs.size == 2 * expected.size &&
     plan.modules.map (·.name) == #["Generated.Merged.Types", "Generated.Merged.Tx"] ++ modules)
  let some types := plan.modules[0]? | throw (IO.userError "missing program source")
  let some tx := plan.modules[1]? | throw (IO.userError "missing transaction source")
  check "the merged spend receives the selected V3 program and its hash"
    ((types.source.splitOn (reprStr target.compiledCode)).length == 2 &&
     (tx.source.splitOn "abbrev spend := Formal.Universal.TxModels.TxM024.spend targetScriptHash").length == 2)
  check "the merged obligations retain the registered property and model snapshots"
    (plan.propertyDefinition == some configured.context.propertyDefinition &&
     plan.jobs.all fun job => job.propertyId == "UP-012" && job.txModelId == some "TxM-024" &&
       job.binding == some configured.context.binding && job.expected == .valid &&
       !job.optionalBranch && job.branchGroup.isNone)
  let hints := if expected.contains "shared" then #[]
    else Preparation.Compatibility.SimpleRecord.hints target
  let arguments := hints.foldl (fun acc tag => acc ++ " " ++ toString tag) ""
  for profile in expected do
    let #[main, support] := plan.jobs.filter (·.component == some profile)
      | throw (IO.userError s!"missing or duplicate signer obligations for {profile}")
    let name := s!"dropSigner_spend_{profile}"
    let context := s!"(spend .{profile})"
    check s!"{profile} uses the original bounded claim and its own earlier applicability proof"
      (main.name == name && support.name == name ++ "_applies" &&
       main.moduleName == s!"Generated.Merged.Checks_{profile}" &&
       support.moduleName == s!"Generated.Merged.Applicability_{profile}" &&
       main.role == .property && support.role == .applicability &&
       main.applicability == some ⟨support.moduleName, support.name⟩ && support.applicability.isNone &&
       main.statement == s!"{``statement} validScriptContext (accepts 1000000) (rejects 1000000) {context}" &&
       support.statement == s!"{``applicability} validScriptContext (accepts 1000000) {context}")
    for (job, defn) in [(main, "statement"), (support, "applicability")] do
      let some source := plan.modules.find? (·.name == job.moduleName)
        | throw (IO.userError s!"missing module {job.moduleName}")
      let proof := s!"theorem {job.name} :\n    {job.statement} := by\n  unfold Formal.Universal.Properties.UP012.{defn}\n  verifyUP012{arguments}\n"
      check s!"{job.name} carries the expected generated declaration" ((source.source.splitOn proof).length == 2)

private def checkMergedRegistration : IO Unit := do
  let model : Model := ⟨"Formal.Universal.TxModels.Definitions.TxM024", TxModels.TxM024.runnable⟩
  let id : CheckId := ⟨"UP-012", 1, "TxM-024"⟩
  let catalogue ← IO.ofExcept (← Catalogue.load #[property UP012.run] #[model])
  check "a single v1 registration retains the full CEK allowance"
    (catalogue.checks == #[id] && UP012.run.fuel == 1000000)
  for old in historicalModels do
    check "historical IDs cannot silently select the merged domain"
      ((catalogue.loadCheck {id with modelId := old.runnable.metadata.id}).toOption.isNone)
  check "the previous merged ID cannot silently select the timed domain"
    ((catalogue.loadCheck {id with modelId := "TxM-020"}).toOption.isNone)
  check "an unregistered version cannot select this binding"
    ((catalogue.loadCheck {id with definitionVersion := 2}).toOption.isNone)
  let configured ← IO.ofExcept (catalogue.loadCheck id)
  let vesting := #["claim", "cancel", "shared"]
  let keyDatum := #["keyDatum", "timed"]
  let projects := "Formal/Universal/Workflow/Tests/Projects/"
  for (folder, profiles) in [("vault", keyDatum), ("linear-vesting", vesting),
      ("distribution-receipt", #["timed"]), ("quorum-certificate", #["timed"])] do
    let name := folder.replace "-" "_"
    let input ← IO.ofExcept ((← Input.read (projects ++ folder ++ "/plutus.json") s!"{name}.{name}").mapError toString)
    checkProfiles configured input.target profiles
  let inputs := "Formal/Universal/Workflow/Tests/UP012/Inputs/"
  let reference ← IO.ofExcept ((← Input.read (inputs ++ "plutus.json") "linear_vesting.linear_vesting").mapError toString)
  checkProfiles configured {reference.target with name := "renamed.vesting"} vesting
  let vault ← IO.ofExcept ((← Input.read (projects ++ "vault/plutus.json") "vault.vault").mapError toString)
  let some spend := vault.target.handlers.find? (·.purpose == some .spend)
    | throw (IO.userError "missing vault spend handler")
  check "the generic redeemer generates no schema hints" (UP012.run.witnessTags vault.target).isEmpty
  check "the pinned vesting route gets no proof hints"
    (UP012.run.witnessTags reference.target).isEmpty
  -- Structural eligibility uses the spending schema. Only vesting requires a sole declared purpose.
  let mint := {spend with purpose := some .mint}
  checkProfiles configured {vault.target with name := reference.target.name, handlers := #[spend, mint]} keyDatum
  checkProfiles configured {reference.target with handlers := reference.target.handlers.push mint} #["timed"]
  checkProfiles configured {vault.target with handlers := #[{spend with datum := none}]} #["timed"]
  checkProfiles configured {vault.target with definitions := none} #["timed"]
  checkProfiles configured {vault.target with handlers := #[spend, spend]} #["timed"]
  let actions ← IO.ofExcept ((← Input.read "Formal/Universal/Properties/Tests/TwoActions/blueprint.json"
    "action_gate.action_gate").mapError toString)
  checkProfiles configured actions.target #["timed"]
  check "fieldless action suggestions preserve tags outside keyDatum"
    (UP012.run.witnessTags actions.target == #[0, 1, 0, 0, 1])
  for name in ["controller_gate", "missing_signature", "never_accept"] do
    let control ← IO.ofExcept ((← Input.read (inputs ++ "reusable.json") s!"{name}.{name}").mapError toString)
    checkProfiles configured control.target keyDatum
    check "a narrow key-datum component coexists with numeric timed hints"
      (UP012.run.witnessTags control.target == #[0, 1, 0, 0])
  let parameter : ArgumentDescription := {schema := .null, title := none, description := none}
  for target in [{vault.target with plutusVersion := "v2"}, {vault.target with parameters := some #[parameter]},
                 {vault.target with handlers := #[mint]}] do
    match Generator.generateOne configured target "Generated.Unsupported" with
    | .error e => check "incompatible targets stop at admission" (e.kind == .unsupported)
    | .ok _ => throw (IO.userError "UP-012 admitted an unsupported target")

def runTests : IO Unit := do
  let reviewed ← IO.ofExcept (← CombinedCheck.read "Formal/Universal/Properties/UP012/Tests/Expected/combined-checks.json")
  let initial := { Historical.run with models := #[modelUse "TxM-007", modelUse "TxM-008"] }
  let before ← IO.ofExcept (← Catalogue.load #[property initial] historicalModels)
  check "the property list determines the registry" (before.checks.size == 2)
  let extended := { initial with models := initial.models.push (modelUse "TxM-009") }
  let after ← IO.ofExcept (← Catalogue.load #[property extended] historicalModels)
  check "adding only a model name enables the third combination"
    (after.checks.map (·.modelId) == #["TxM-007", "TxM-008", "TxM-009"])
  check "an unlisted model cannot be loaded"
    ((before.loadCheck { propertyId := "UP-012", definitionVersion := 1, modelId := "TxM-009" }).toOption.isNone)
  for (modelId, fixture, selector) in [
      ("TxM-007", "Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json", "linear_vesting.linear_vesting"),
      ("TxM-008", "Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json", "linear_vesting.linear_vesting"),
      ("TxM-009", "Formal/Universal/Workflow/Tests/UP001/Inputs/plutus.json", "vault.vault")] do
    let input ← IO.ofExcept ((← Input.read fixture selector).mapError toString)
    let id : CheckId := { propertyId := "UP-012", definitionVersion := 1, modelId }
    let configured ← IO.ofExcept (after.loadCheck id)
    let some expected := reviewed.find? (fun entry => entry.txModelId? == some id.modelId)
      | throw (IO.userError "missing reviewed combination fixture")
    check s!"{id.modelId}: the full reviewed property/model limitations are preserved"
      (configured.context.binding.combinedCheck == expected)
    let previous ← IO.ofExcept (← Formal.Universal.Workflow.Tests.Legacy.Candidates.Catalogue.loadCheck "UP-012" 1 modelId)
    let plan ← IO.ofExcept ((Generator.generateOne configured input.target "Generated.Experiment").mapError toString)
    let old ← IO.ofExcept ((Generator.generateOne previous input.target "Generated.Experiment").mapError toString)
    check s!"{modelId}: main and applicability jobs preserve identities and formulae"
      (plan.jobs.size == 2 && plan.jobs.size == old.jobs.size &&
       (plan.jobs.zip old.jobs).all fun (current, prior) =>
         current.name == prior.name && normalize current.statement == normalize prior.statement &&
         current.expected == prior.expected && current.role == prior.role &&
         current.applicability == prior.applicability && current.txModelId == prior.txModelId)
    check s!"{modelId}: selected binding and scope are retained"
      (plan.jobs.all fun job => job.binding == some configured.context.binding && !job.scope.isEmpty)
    check s!"{modelId}: actual supplied program is embedded"
      (plan.modules.any fun source =>
        (source.source.splitOn (reprStr input.target.compiledCode)).length == 2)
    let versionError := Generator.generateOne configured { input.target with plutusVersion := "v2" }
      "Generated.Unsupported"
    check s!"{modelId}: unsupported inputs stop before proving" versionError.toOption.isNone
  for invalid in [
      { extended with models := #[modelUse "TxM-999"] },
      { extended with models := #[modelUse "TxM-007", modelUse "TxM-007"] },
      { extended with statement := { extended.statement with definition := ``Nat.add } }] do
    check "bad model names, duplicate selections, and wrong definitions are rejected"
      (← Catalogue.load #[property invalid] historicalModels).toOption.isNone
  let some firstModel := historicalModels[0]? | throw (IO.userError "missing model fixture")
  check "duplicate model exports are rejected"
    (← Catalogue.load #[property extended] (historicalModels.push firstModel)).toOption.isNone
  checkHistoricalRegistration
  checkMergedRegistration
  SharedActions.run
  IO.println "Declarative UP-012 checks passed for TxM-024, legacy bindings, action replays and linked applicability."

end Formal.Universal.Properties.UP012.Tests

def main : IO Unit := Formal.Universal.Properties.UP012.Tests.runTests
