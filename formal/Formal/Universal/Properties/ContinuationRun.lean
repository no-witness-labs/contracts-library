import Formal.Universal.TxModels.ContinuationProfiles
import Formal.Universal.Workflow.Declarative.Types
import Formal.Universal.Workflow.Preparation.Compatibility

namespace Formal.Universal.Properties.ContinuationRun

open Workflow.Declarative (Component Goal)
open TxModels.TxM021 (profiles)
open Workflow.Preparation.Compatibility.SimpleRecord

/-- Select a proof attempt only. Every transition is checked against the program. -/
def scheduledLayout (tags : List Nat) : Bool :=
  match unpackUpTo 4 tags with
  | some s => s.fields == [.bytes, .integer, .integer, .integer] && s.actions == [0]
  | none => false

/-- Only shared spending jobs use the record search. The pinned tactics
    retain their original declarations and arguments. -/
def witnessTags (target : Workflow.TargetDescription) : Array Nat := Id.run do
  unless (TxModels.TxM019.actions target).isEmpty do return #[]
  let prior := hints target
  if !prior.isEmpty then return prior
  let wider := acceptanceHints 4 target
  return if scheduledLayout wider.toList then wider else #[]

/-- A search heuristic only. The proof independently checks both actions,
    arbitrary raw data and the complete compiled program. -/
def transitionLayout (tags : List Nat) : Bool :=
  match Workflow.Preparation.Compatibility.SimpleRecord.unpack tags with
  | some s => s.fields == [.bytes, .byteList, .integer] &&
      s.actions.contains 0 && s.actions.contains 1
  | none => false

/-- Both jobs can need a scheduled signer proof. The signed transition
    comparison is used only by the shared implication. -/
def transitionHeartbeats (target : Workflow.TargetDescription) (job : Workflow.CheckJob) : Option Nat :=
  let tags := (witnessTags target).toList
  if job.component == some "shared" &&
      (scheduledLayout tags || (job.role == .property && transitionLayout tags)) then some 8000000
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
