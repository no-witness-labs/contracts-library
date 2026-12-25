import Formal.Universal.Properties.ContinuationCheck

namespace Formal.Universal.Properties.Tests.ContinuationFallback

open Lean Meta Elab Tactic

-- Match the generated abbreviation in the current proof namespace.
abbrev context := TxModels.TxM022.context (ContinuationCheck.bytes 28 1)

/-- A solver fallback must see the underlying family. Definitional equality
    alone would also succeed with the dependent wrapper still present. -/
private def checkReduction (expected : Name) : TacticM Unit := do
  let before ← getMainTarget
  ContinuationCheck.unfoldProfile
  let after ← getMainTarget
  unless ← isDefEq before after do throwError "fallback changed the proposition"
  if (after.find? fun e => e.isConstOf ``context || e.isConstOf ``TxModels.TxM022.context).isSome then
    throwError "fallback left the dependent wrapper in the goal"
  unless (after.find? (·.isConstOf expected)).isSome do
    throwError "fallback lost the expected spending family"

example : ∀ p, context (.pinned .claim) p = context (.pinned .claim) p := by
  run_tac checkReduction ``TxModels.TxM021.context
  intro p
  rfl

example : ∀ p, context .shared p = context .shared p := by
  run_tac checkReduction ``TxModels.TxM016.spend
  intro p
  rfl

end Formal.Universal.Properties.Tests.ContinuationFallback
