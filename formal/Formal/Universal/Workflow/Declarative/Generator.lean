import Formal.Universal.Workflow.Declarative.Types
import Formal.Universal.Workflow.Preparation.Program
import Formal.Universal.Workflow.Preparation.Compatibility

namespace Formal.Universal.Workflow.Declarative

open Lean Generator

private def identifier (name : String) : Bool :=
  !name.isEmpty && name.toList.all (fun c => c.isAlphanum || c == '_') &&
    !(name.toList.head!).isDigit

private def contextAlias (model : Model) : String :=
  (model.runnable.context.toString.splitOn ".").getLast!

private def renderGoal (goal : Goal) (run : PropertyRun) (context : String) : String :=
  String.intercalate " " ([goal.definition.toString] ++
    (goal.arguments.map (·.replace "{fuel}" (toString run.fuel))).toList ++ [context])

private def admit (target : TargetDescription) (model : Model) : Except Error Unit := do
  unless target.plutusVersion == model.runnable.metadata.plutus_version do
    throw ⟨.unsupported, "model and validator have different Plutus versions"⟩
  match model.runnable.admission with
  | .unparameterizedV3 =>
    unless target.plutusVersion == "v3" && (target.parameters.getD #[]).isEmpty do
      throw ⟨.unsupported, "the model requires an unparameterized Plutus V3 program"⟩
  | .unparameterizedSpendingV3 =>
    unless target.plutusVersion == "v3" && (target.parameters.getD #[]).isEmpty &&
        target.declaredPurposes.contains .spend do
      throw ⟨.unsupported, s!"{model.runnable.metadata.id}: requires an unparameterized V3 program with a spending handler"⟩
  | .spending inputs =>
    Preparation.Compatibility.check target inputs
      |>.mapError fun message => ⟨.unsupported, s!"{model.runnable.metadata.id}: {message}"⟩
  | .pinnedSpending programs =>
    unless target.isPinnedSpending programs do
      throw ⟨.unsupported, s!"{model.runnable.metadata.id}: requires an admitted pinned V3 spending program"⟩

/-- Generate the same property definition for any selected, admitted context builder. -/
def generate (propertyId : String) (property : Property) (model : Model) (target : TargetDescription)
    (modulePrefix : String) : Except Error GenerationPlan := do
  let run := property.run
  let modelId := model.runnable.metadata.id
  unless run.modelIds.contains modelId do
    throw ⟨.unsupported, s!"model {modelId} is not enabled by this property"⟩
  let context := contextAlias model
  unless identifier context && identifier run.theoremPrefix && identifier run.proofTactic &&
      validModuleName model.moduleName && validModuleName property.definitionModule &&
      validModuleName property.runModule do
    throw ⟨.invalidPlan, "invalid model, property, or theorem declaration name"⟩
  if run.fuel == 0 then throw ⟨.invalidPlan, "the property must declare a positive CEK bound"⟩
  admit target model
  let skip ← run.skipReason target model
  if let some reason := skip then
    return { targetName := target.name, modules := #[], jobs := #[], notes := #[reason] }
  let suffix := run.theoremSuffix model
  unless identifier suffix do
    throw ⟨.invalidPlan, "invalid property theorem suffix"⟩
  let name := s!"{run.theoremPrefix}_{suffix}"
  let defaultModule := s!"{modulePrefix}.Checks"
  let appliesModule := s!"{modulePrefix}.Applicability"
  let applicabilityFirst := run.applicabilityFirst model
  let scope := run.scope ++ " Model: " ++ model.runnable.metadata.description
  let pair (moduleName name context : String) (component : Option String) (optionalBranch : Bool)
      (branchGroup : Option String) (statement : Goal) (support : Option Goal) : Array (CheckJob × Lean.Name) := Id.run do
    let supportModule := if applicabilityFirst then
      component.map (fun part => s!"{appliesModule}_{part}") |>.getD appliesModule
      else moduleName
    let main : CheckJob := {
      propertyId, name, moduleName, statement := renderGoal statement run context
      expected := .valid, scope, txModelId := some modelId, component, optionalBranch, branchGroup
      applicability := support.map fun _ => { moduleName := supportModule, name := name ++ "_applies" } }
    let jobs := #[(main, statement.definition)]
    let some goal := support | return jobs
    let witness : CheckJob := {
      propertyId, name := name ++ "_applies", moduleName := supportModule, statement := renderGoal goal run context
      expected := .valid, scope, role := .applicability, txModelId := some modelId, component }
    return jobs.push (witness, goal.definition)
  let components := run.components model
  let mut goals := #[]
  let mut skippedComponents := #[]
  let mut notes := #[scope]
  if components.isEmpty then
    goals := pair defaultModule name context none false none run.statement run.applicability
  else
    let names := components.toList.map (·.name)
    unless names.all identifier && names.eraseDups.length == names.length do
      throw ⟨.invalidPlan, "invalid or duplicate component name"⟩
    for part in components do
      unless part.appliesTo target do continue
      if let some reason := part.skipReason target then
        skippedComponents := skippedComponents.push part.name
        notes := notes.push reason
      else
        let ctx := part.contextArgument.map (fun arg => s!"({context} {arg})") |>.getD context
        let group := if applicabilityFirst || part.applicability.isNone then
          s!"{defaultModule}_{part.name}" else defaultModule
        goals := goals ++ pair group (name ++ "_" ++ part.name) ctx (some part.name) part.optionalBranch
          part.branchGroup part.statement part.applicability
  if goals.isEmpty then
    return { targetName := target.name, modules := #[], jobs := #[], notes, skippedComponents }
  let names := goals.toList.map (fun (job, _) => job.name)
  unless names.eraseDups.length == names.length do
    throw ⟨.invalidPlan, "duplicate generated theorem name"⟩
  let types ← Preparation.Program.support target modulePrefix model.runnable.bindTargetHash
    |>.mapError fun message => ⟨.invalidPlan, message⟩
  let hashArgument := if model.runnable.bindTargetHash then " targetScriptHash" else ""
  let tx := String.intercalate "\n" [
    "-- Generated from the selected native model; no model-specific emitter.",
    s!"import {model.moduleName}", s!"import {modulePrefix}.Types", "",
    s!"namespace {modulePrefix}",
    s!"abbrev {context} := {model.runnable.context}{hashArgument}",
    s!"end {modulePrefix}", ""]
  let mut modules := #[types, ⟨s!"{modulePrefix}.Tx", tx⟩]
  let jobs := goals.map Prod.fst
  -- Render only decimal naturals. No blueprint text enters a tactic.
  let tags := (run.witnessTags target).foldl (fun s tag => s ++ " " ++ toString tag) ""
  -- Visit the linked support before its claim, retaining component order and shared modules.
  let groups := jobs.toList.flatMap fun job =>
    match job.applicability with
    | some support => [support.moduleName, job.moduleName]
    | none => [job.moduleName]
  for group in groups.eraseDups do
    let mut proofImports := #[]
    let mut declarations := #[]
    for (job, definition) in goals do
      if job.moduleName != group then continue
      let mut tactic := run.proofTactic
      if let some method := run.proofFor target job then
        unless validModuleName method.moduleName && identifier method.tactic do
          throw ⟨.invalidPlan, "invalid proof module or tactic name"⟩
        unless proofImports.contains method.moduleName do
          proofImports := proofImports.push method.moduleName
        tactic := method.tactic
      let mut options := ""
      if let some limit := run.declarationHeartbeats target job then
        if limit == 0 then throw ⟨.invalidPlan, "theorem heartbeat limit must be positive"⟩
        options := s!"set_option maxHeartbeats {limit} in\n"
      declarations := declarations.push
        s!"{options}theorem {job.name} :\n    {job.statement} := by\n  unfold {definition}\n  {tactic}{tags}\n"
    let extraImports := proofImports.toList.map fun name => s!"import {name}"
    let checks := String.intercalate "\n" ([
      "-- Generated from property-owned Run.lean and the selected native model.",
      "import Blaster", "import Formal.Universal.Support.Execution",
      s!"import {property.definitionModule}", s!"import {property.runModule}", s!"import {modulePrefix}.Types",
      s!"import {modulePrefix}.Tx"] ++ extraImports ++ ["", "set_option Elab.async false", "",
      s!"namespace {modulePrefix}", "open CardanoLedgerApi.V3 (validScriptContext)", "",
      String.intercalate "\n" declarations.toList, s!"end {modulePrefix}", ""])
    modules := modules.push ⟨group, checks⟩
  return { targetName := target.name, modules, jobs, notes, skippedComponents }

end Formal.Universal.Workflow.Declarative
