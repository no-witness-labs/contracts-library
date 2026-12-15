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

/-- A program receives all the profiles of its pinned actions or just
    the shared spending profile. Both choices keep independent support. -/
def sharedComponents (statement applicability : Lean.Name) : Array Component :=
  let pinned := profiles.map fun part =>
    component statement applicability part.name ("(.pinned ." ++ part.name ++ ")")
      (fun target => (TxModels.TxM019.actions target).contains part.action)
  pinned.push (component statement applicability "shared" ".shared"
    (fun target => (TxModels.TxM019.actions target).isEmpty))

end Formal.Universal.Properties.ContinuationRun
