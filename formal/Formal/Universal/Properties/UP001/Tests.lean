import Formal.Universal.Properties.UP001.Run
import Formal.Universal.Properties.UP001.Tests.CertificateFallback
import Formal.Universal.Properties.UP001.Tests.SharedPurposes
import Formal.Universal.TxModels.Definitions.TxM017
import Formal.Universal.Workflow.Declarative.Catalogue
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Tests.Support
import Formal.Universal.Workflow.Tests.UP001.DefinitionEquivalence
import Formal.Universal.Workflow.Tests.Legacy.Candidates.UP001

namespace Formal.Universal.Properties.UP001.Tests

open Lean Formal.Universal.Workflow Formal.Universal.Workflow.Declarative Formal.Universal.Workflow.Tests.Support

private def model : Model :=
  ⟨"Formal.Universal.TxModels.Definitions.TxM017", TxModels.TxM017.runnable⟩

private def property : Property := {
  run := UP001.run
  runModule := "Formal.Universal.Properties.UP001.Run"
  definitionModule := "Formal.Universal.Properties.UP001.Definition"
  metadataPath := "Formal/Universal/Properties/UP001/metadata.json" }

private def id : CheckId := ⟨"UP-001", 1, "TxM-017"⟩

private def purposes : Array Purpose := #[.spend, .mint, .withdraw, .publish, .vote, .propose]

private def checkSelection (configured : Generator.ConfiguredCheck) (base : TargetDescription)
    (handler : HandlerDescription) (declared : Array Purpose) : IO Unit := do
  let handlers := declared.map fun p => {handler with name := p.name, purpose := some p}
  let target := {base with handlers := handlers.push {handler with name := "else", purpose := none}}
  let plan ← IO.ofExcept ((Generator.generateOne configured target "Generated.Parity").mapError toString)
  let eligible := purposes.filter fun p => !declared.contains p
  check "only declared handlers are excluded"
    (plan.skippedComponents == declared.map (·.name))
  check "one property obligation per undeclared purpose"
    (plan.jobs.map (·.component) == eligible.map (fun p => some p.name))
  if eligible.isEmpty then
    check "fully declared check skips without proof modules"
      (plan.status == .noObligations && plan.modules.isEmpty)
  else
    check "partially declared check executes every eligible case"
      (plan.status == .ready && plan.modules.size == 2 + eligible.size)
  for (p, job) in eligible.zip plan.jobs do
    let name := s!"otherPurpose_ctx_{p.name}"
    let expected := s!"Formal.Universal.Properties.UP001.statement (accepts 5000000) (ctx .{p.name})"
    check s!"{p.name}: full purpose slice, original predicate and registered bound"
      (job.name == name && job.moduleName == s!"Generated.Parity.Checks_{p.name}" &&
       job.statement == expected && job.role == .property && job.expected == .valid &&
       job.applicability.isNone && !job.optionalBranch && job.txModelId == some id.modelId &&
       job.binding == some configured.context.binding)
    check s!"{p.name}: submitted declaration carries its own obligation"
      (plan.modules.any fun m => m.name == job.moduleName &&
        (m.source.splitOn s!"theorem {name} :").length == 2 &&
        (m.source.splitOn expected).length == 2)

def runTests : IO Unit := do
  let catalogue ← IO.ofExcept (← Catalogue.load #[property] #[model])
  check "UP-001 registers one purpose model at the original fuel"
    (catalogue.checks == #[id] && UP001.run.fuel == 5000000 && UP001.run.applicability.isNone)
  let configured ← IO.ofExcept (catalogue.loadCheck id)
  check "the combined binding retains the registered property and model limits"
    (configured.context.propertyDefinition.primary? == some (``statement).toString &&
     configured.context.binding.txModel.id? == some id.modelId &&
     !UP001.run.models[0]!.limitations.isEmpty &&
     (configured.context.binding.combinedCheck.toJson.getObjVal? "limitations").toOption ==
       some (toJson UP001.run.models[0]!.limitations))
  let old ← IO.ofExcept (← CombinedCheck.read "Formal/Universal/Properties/UP001/Tests/Expected/combined-checks.json")
  let originalIds := Formal.Universal.Workflow.Tests.Legacy.Candidates.UP001.modelIds
  check "all six historical model IDs can still be read from their recorded metadata"
    (old.size == originalIds.size && originalIds.all fun modelId => old.any (·.txModelId? == some modelId))
  for modelId in originalIds do
    check s!"{modelId}: a retired check cannot silently run a different domain"
      ((catalogue.loadCheck {id with modelId}).toOption.isNone)

  let input ← IO.ofExcept ((← Input.read "Formal/Universal/Workflow/Tests/UP001/Inputs/plutus.json" "vault.vault").mapError toString)
  let prepared ← IO.ofExcept ((Generator.generateOne configured input.target "Generated.Up001").mapError toString)
  check "the submitted program and model constructor come from the selected target and binding"
    (prepared.modules.any (fun m => m.name == "Generated.Up001.Types" &&
       (m.source.splitOn s!"singleCborEncodedScriptFromHexM {reprStr input.target.compiledCode}").length == 2) &&
     prepared.modules.any (fun m => m.name == "Generated.Up001.Tx" &&
       (m.source.splitOn "abbrev ctx := Formal.Universal.TxModels.TxM017.ctx").length == 2))
  let some handler := input.target.handlers.find? (·.purpose == some .spend)
    | throw (IO.userError "missing spend handler fixture")
  -- Exercise all 64 handler sets; each target also contains a fallback entry.
  for mask in [:2 ^ purposes.size] do
    let declared := purposes.toList.zipIdx.filterMap fun (p, i) => if mask.testBit i then some p else none
    checkSelection configured input.target handler declared.toArray

  let fullyDeclared := {input.target with handlers := purposes.map fun p => {handler with purpose := some p}}
  let parameter : ArgumentDescription := {schema := .null, title := none, description := none}
  for unsupported in [{fullyDeclared with plutusVersion := "v2"}, {fullyDeclared with parameters := some #[parameter]}] do
    check "admission precedes declared-purpose skipping"
      (match Generator.generateOne configured unsupported "Generated.Unsupported" with
       | .error error => error.kind == .unsupported
       | .ok _ => false)
  let badName := {property with run := {property.run with theoremSuffix := fun _ => "bad/name"}}
  let invalid ← IO.ofExcept (← Catalogue.load #[badName] #[model])
  let checkName ← IO.ofExcept (invalid.loadCheck id)
  check "invalid theorem names fail before Lean source generation"
    (match Generator.generateOne checkName input.target "Generated.Invalid" with
     | .error error => error.kind == .invalidPlan
     | .ok _ => false)
  IO.println "Declarative UP-001 checks passed: one model, six exact purpose slices, 64 declaration sets."

end Formal.Universal.Properties.UP001.Tests

def main : IO Unit := Formal.Universal.Properties.UP001.Tests.runTests
