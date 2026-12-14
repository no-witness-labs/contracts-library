import Formal.Universal.TxModels.ContinuationProfiles
import Formal.Universal.Workflow.Declarative.Types

namespace Formal.Universal.Properties.ContinuationRun

open Workflow.Declarative (Component Goal)
open TxModels.TxM021 (Profile profiles)

def goal (name : Lean.Name) : Goal :=
  ⟨name, #["validScriptContext", "(accepts {fuel})", "(rejects {fuel})"]⟩

/-- A proved empty guard excludes just that profile. Every applicable profile
    must have its own witness before the implication can count as a PASS. -/
def components (statement applicability : Lean.Name) : Array Component :=
  profiles.map fun part => {
    name := part.name
    statement := goal statement
    applicability := some (goal applicability)
    optionalBranch := true
    contextArgument := some ("." ++ part.name)
    appliesTo := fun target => (TxModels.TxM019.actions target).contains part.action }

end Formal.Universal.Properties.ContinuationRun
