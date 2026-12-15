import Formal.Universal.TxModels.OrderActions
import Formal.Universal.TxModels.Artifacts.LinearVesting
import Formal.Universal.TxModels.Definitions.TxM014
import Formal.Universal.TxModels.Receipt

namespace Formal.Universal.TxModels.TxM019

open Formal.Universal.Workflow (TargetDescription)

inductive Action where
  | spend | claim | cancel | indexed | unordered | update | ratify | rotate
  deriving DecidableEq, Repr

def Action.name : Action → String
  | .spend => "spend"
  | .claim => "claim"
  | .cancel => "cancel"
  | .indexed => "indexed"
  | .unordered => "unordered"
  | .update => "update"
  | .ratify => "ratify"
  | .rotate => "rotate"

/-- Each exact program pin determines its family of actions, independent of the
    name of the selected target. -/
def profiles : Array (Array String × Array Action) := #[
  (#[TxM015.compiledCode], #[.spend]),
  (Artifacts.LinearVesting.compiledPrograms, #[.claim, .cancel]),
  (#[Receipt.compiledCode], #[.indexed, .unordered]),
  (#[TxM014.compiledCode], #[.update, .ratify, .rotate])]

def actions (target : TargetDescription) : Array Action :=
  profiles.flatMap fun (programs, allowed) =>
    if target.isPinnedSpending programs then allowed else #[]

end Formal.Universal.TxModels.TxM019
