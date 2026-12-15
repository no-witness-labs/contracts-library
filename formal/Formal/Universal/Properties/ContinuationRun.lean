import Formal.Universal.TxModels.ContinuationProfiles
import Formal.Universal.Workflow.Declarative.Types

namespace Formal.Universal.Properties.ContinuationRun

open Workflow.Declarative (Component Goal)
open TxModels.TxM021 (profiles)

def goal (name : Lean.Name) : Goal :=
  ⟨name, #["validScriptContext", "(accepts {fuel})", "(rejects {fuel})"]⟩

/-- A proved empty guard excludes just that profile. Every applicable profile
    must have its own witness before the implication can count as a PASS. -/
private def component (statement applicability : Lean.Name) (name arg : String)
    (eligible : Workflow.TargetDescription → Bool) : Component := {
  name, statement := goal statement, applicability := some (goal applicability)
  optionalBranch := true, contextArgument := some arg, appliesTo := eligible }

def components (statement applicability : Lean.Name) : Array Component :=
  profiles.map fun part =>
    component statement applicability part.name ("." ++ part.name)
      (fun target => (TxModels.TxM019.actions target).contains part.action)

/-- TxM-022 uses the original action families on their exact pins. A program
    without a pinned action gets just the shared spending pair. -/
def sharedComponents (statement applicability : Lean.Name) : Array Component :=
  let pinned := (components statement applicability).map fun part =>
    { part with contextArgument := some ("(.pinned ." ++ part.name ++ ")") }
  pinned.push (component statement applicability "shared" ".shared"
    (fun target => (TxModels.TxM019.actions target).isEmpty))

end Formal.Universal.Properties.ContinuationRun
