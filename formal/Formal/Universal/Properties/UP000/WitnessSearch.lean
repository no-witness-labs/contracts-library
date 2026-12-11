import Blaster
import Formal.Universal.TxModels.Definitions.TxM016
import PlutusCore.UPLC

namespace Formal.Universal.Properties.UP000
open PlutusCore.UPLC.CekMachine (State)
open Formal.Universal.TxModels.TxM016 (candidates)
private def isUnit : State → Bool
  | .Halt (.VCon .Unit) => true
  | _ => false

private theorem unitSound (s : State) (h : isUnit s = true) : s = .Halt (.VCon .Unit) := by
  unfold isUnit at h
  split at h <;> first | rfl | contradiction

open Lean Elab Tactic in
/-- Prove UP-000 by exhibiting a model-valid transaction that reaches unit on
the supplied program at its declared bound. Exhausting the examples leaves
the original existential goal for Blaster. -/
elab "verifyUP000" : tactic => do
  for n in [:candidates.length] do
    let i := Syntax.mkNumLit (toString n)
    let attempt ← `(tactic| exact ⟨candidates[$i]'(by decide),
      by native_decide, unitSound _ (by native_decide)⟩)
    let solved ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
      evalTactic attempt
      unless (← getGoals).isEmpty do throwError "incomplete witness"
    if solved then
      logInfo m!"UP-000 TxM-016 verified native witness {n}"
      return
  evalTactic (← `(tactic| blaster))
end Formal.Universal.Properties.UP000
