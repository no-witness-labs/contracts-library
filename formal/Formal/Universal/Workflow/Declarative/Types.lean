import Formal.Universal.Workflow.Generator.Single
import Formal.Universal.TxModels.Runnable

namespace Formal.Universal.Workflow.Declarative

structure Model where
  moduleName : String
  runnable : Formal.Universal.TxModels.Runnable

/-- A property supplies its checked Lean definition and the arguments before the model. -/
structure Goal where
  definition : Lean.Name
  arguments : Array String

/-- A named property obligation, optionally linked to an applicability witness. -/
structure Component where
  name : String
  statement : Goal
  applicability : Option Goal := none
  optionalBranch : Bool := false
  /-- At least one optional branch in each group must be applicable for a PASS. -/
  branchGroup : Option String := none
  /-- Apply the model's context function to this argument for the component's jobs. -/
  contextArgument : Option String := none
  /-- Select the components belonging to the target's action family. -/
  appliesTo : TargetDescription → Bool := fun _ => true
  /-- Record an excluded component without generating a proof obligation for it. -/
  skipReason : TargetDescription → Option String := fun _ => none

/-- One enabled model and the reviewed limitations of this property/model pairing. -/
structure ModelUse where
  id : String
  limitations : Array String := #[]
  deriving Inhabited, BEq, Repr

/-- An additional proof module and tactic selected for one generated obligation. -/
structure ProofMethod where
  moduleName : String
  tactic : String

/-- Property-owned instructions. Adding an existing model changes only `models`. -/
structure PropertyRun where
  models : Array ModelUse
  statement : Goal
  applicability : Option Goal := none
  /-- A nonempty array replaces the single job pair with the property's model-specific decomposition. -/
  components : Model → Array Component := fun _ => #[]
  /-- Tactic used after unfolding the property definition in a generated job. -/
  proofTactic : String := "blaster"
  /-- Optional natural-number arguments for witness search. These affect only
      the proof attempt, never the generated proposition or admission. -/
  witnessTags : TargetDescription → Array Nat := fun _ => #[]
  /-- Optional compiled-program proof. Its import is confined to the selected module. -/
  proofFor : TargetDescription → CheckJob → Option ProofMethod := fun _ _ => none
  /-- Optional positive Lean elaboration limit for one theorem. The evaluator
      bound and the pairing deadline are independent of this setting. -/
  declarationHeartbeats : TargetDescription → CheckJob → Option Nat := fun _ _ => none
  theoremPrefix : String
  fuel : Nat
  scope : String
  /-- A property can omit a target/model pairing without creating a proof verdict. -/
  skipReason : TargetDescription → Model → Except Generator.Error (Option String) :=
    fun _ _ => pure none
  /-- Preserve property-specific theorem names independently of the context alias. -/
  theoremSuffix : Model → String := fun model =>
    (model.runnable.context.toString.splitOn ".").getLast!
  /-- Compile linked applicability before its claim under the same pairing deadline.
      Each enabled component gets its own modules in declaration order. -/
  applicabilityFirst : Model → Bool := fun _ => false

/-- Discovery reads the enabled IDs from the same list that owns their limitations. -/
def PropertyRun.modelIds (run : PropertyRun) : Array String := run.models.map (·.id)

/-- Discovery supplies file locations; authors do not repeat them in their declarations. -/
structure Property where
  run : PropertyRun
  runModule : String
  definitionModule : String
  metadataPath : System.FilePath

end Formal.Universal.Workflow.Declarative
