import Formal.Universal.Workflow.Metadata.TxModel

namespace Formal.Universal.Workflow

private def asciiLetter (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

private def moduleSegment (segment : String) : Bool :=
  match segment.data with
  | [] => false
  | first :: rest =>
    'A' ≤ first && first ≤ 'Z' &&
      rest.all (fun c => asciiLetter c || c.isDigit || c == '_') &&
      !["Type", "Prop", "Sort"].contains segment

/-- Module names accepted by generation and isolated artifact writing. -/
def validModuleName (name : String) : Bool :=
  (name.splitOn ".").all moduleSegment

inductive ExpectedResult where
  | valid | falsified
  deriving BEq, Repr

structure GeneratedModule where
  name : String
  source : String

inductive JobRole where
  | property | applicability
  deriving BEq, Repr

def JobRole.label : JobRole → String
  | .property => "property"
  | .applicability => "applicability"

/-- A reference to one obligation in the current generation plan. -/
structure JobRef where
  moduleName : String
  name : String
  deriving BEq, Repr

/-- A job declares its expectation; downstream code need not interpret property IDs. -/
structure CheckJob where
  propertyId : String
  name : String
  moduleName : String
  statement : String
  expected : ExpectedResult
  scope : String
  role : JobRole := .property
  applicability : Option JobRef := none
  /-- Model selected by registered construction code, independently of descriptions. -/
  txModelId : Option String := none
  binding : Option CheckBinding := none
  /-- A named part of a multi-part claim, shared with its applicability job. -/
  component : Option String := none
  /-- A proved empty guard can make this property branch inapplicable. -/
  optionalBranch : Bool := false
  /-- Optional branches with no group retain the original single-group semantics. -/
  branchGroup : Option String := none

inductive GenerationStatus where
  | ready | noObligations
  deriving BEq, Repr

structure GenerationPlan where
  targetName : String
  modules : Array GeneratedModule
  jobs : Array CheckJob
  notes : Array String := #[]
  status : GenerationStatus := .ready
  propertyDefinition : Option PropertyDefinition := none
  bindingsRequired : Bool := false
  /-- Named components excluded for this target before execution. -/
  skippedComponents : Array String := #[]

/-- Validate retained identities without using descriptions to choose executable code. -/
def GenerationPlan.validateBindings (plan : GenerationPlan) : Except String Unit := do
  for component in plan.skippedComponents do
    if component.trim.isEmpty || (plan.skippedComponents.filter (· == component)).size != 1 ||
        plan.jobs.any (·.component == some component) then
      throw s!"invalid skipped component: {component}"
  for job in plan.jobs do
    if let some group := job.branchGroup then
      if !job.optionalBranch || group.trim.isEmpty then
        throw s!"invalid optional branch group for {job.name}"
    if job.optionalBranch && (job.role != .property || job.component.isNone ||
        job.applicability.isNone || job.expected != .valid) then
      throw s!"invalid optional branch metadata for {job.name}"
    if let some component := job.component then
      let siblings := plan.jobs.filter fun other =>
        other.propertyId == job.propertyId && other.txModelId == job.txModelId &&
        other.binding == job.binding && other.component == some component
      let properties := siblings.filter (·.role == .property)
      let supports := siblings.filter (·.role == .applicability)
      let [main] := properties.toList
        | throw s!"component {component} requires one property obligation"
      unless !component.trim.isEmpty do throw s!"empty component for {job.name}"
      match main.applicability, supports.toList with
      | none, [] => pure ()
      | some link, [support] =>
        unless link == { moduleName := support.moduleName, name := support.name } &&
            support.expected == .valid && support.applicability.isNone do
          throw s!"invalid component or applicability link for {job.name}"
      | _, _ => throw s!"invalid component or applicability link for {job.name}"
    match job.binding with
    | none =>
      if plan.bindingsRequired then throw s!"missing model binding for {job.name}"
    | some binding =>
      let some definition := plan.propertyDefinition
        | throw s!"model binding for {job.name} has no property definition"
      binding.validate job.propertyId definition
      unless job.txModelId == binding.combinedCheck.txModelId? do
        throw s!"model binding does not match the registered construction for {job.name}"
      for other in plan.jobs do
        if let some otherBinding := other.binding then
          if binding.txModel.id? == otherBinding.txModel.id? &&
              binding.txModel != otherBinding.txModel then
            throw "conflicting transaction-model snapshots for the same ID"
          if binding.combinedCheck.propertyId? == otherBinding.combinedCheck.propertyId? &&
              binding.combinedCheck.definitionVersion? == otherBinding.combinedCheck.definitionVersion? &&
              binding.combinedCheck.txModelId? == otherBinding.combinedCheck.txModelId? &&
              binding.combinedCheck != otherBinding.combinedCheck then
            throw "conflicting combined-check snapshots for the same property/model pair"

end Formal.Universal.Workflow
