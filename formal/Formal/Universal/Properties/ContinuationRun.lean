import Formal.Universal.TxModels.ContinuationProfiles
import Formal.Universal.Workflow.Declarative.Types
import Formal.Universal.Workflow.Preparation.Compatibility

namespace Formal.Universal.Properties.ContinuationRun

open Workflow.Declarative (Component Goal)
open TxModels.TxM021 (profiles)

/-- Only shared spending jobs use the record search. The pinned tactics
    retain their original declarations and arguments. -/
def witnessTags (target : Workflow.TargetDescription) : Array Nat :=
  if (TxModels.TxM019.actions target).isEmpty then
    Workflow.Preparation.Compatibility.SimpleRecord.hints target
  else #[]

/-- A search heuristic only. The proof independently checks both actions,
    arbitrary raw data and the complete compiled program. -/
def transitionLayout (tags : List Nat) : Bool :=
  match Workflow.Preparation.Compatibility.SimpleRecord.unpack tags with
  | some s => s.fields == [.bytes, .byteList, .integer] &&
      s.actions.contains 0 && s.actions.contains 1
  | none => false

/-- Only the shared implication can need the signed transition proof. -/
def transitionHeartbeats (target : Workflow.TargetDescription) (job : Workflow.CheckJob) : Option Nat :=
  if job.role == .property && job.component == some "shared" &&
      transitionLayout (witnessTags target).toList then some 8000000
  else none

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
