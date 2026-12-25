import Formal.Universal.Properties.UP007.SharedVerify

namespace Formal.Universal.Properties.UP007.Tests.Transition

open Lean Elab Tactic Meta
open PlutusCore.UPLC.Term (Program)
open CardanoLedgerApi.V3 (validScriptContext)
open ContinuationRun (transitionLayout scheduledLayout)

example : transitionLayout [7, 3, 0, 1, 2, 1, 0] = true := by decide
example : transitionLayout [7, 3, 0, 1, 2, 0] = false := by decide
example : transitionLayout [7, 3, 0, 2, 1, 0, 1] = false := by decide

example : scheduledLayout [7, 4, 0, 2, 2, 2, 0] = true := by decide
example : scheduledLayout [7, 4, 0, 2, 2, 2, 0, 1] = false := by decide
example : scheduledLayout [7, 4, 2, 0, 2, 2, 0] = false := by decide

private def unrelated : Program := .Program (.Version 1 1 0) (.Lam "ctx" (.Const .Unit))

/-- Having the expected schema cannot justify a proof for an unrelated program. -/
elab "checkTransitionMiss" : tactic => do
  let before ← getGoals
  let goal ← getMainTarget
  let attempt ← `(tactic| refine (iff_true_intro (HeadStake.applies unrelated
    (SignedTransition.certificate (by checkSignedTransition unrelated))
    "sample" Support.ledgerFuel validScriptContext)).2 ?_)
  if ← ContinuationCheck.checked attempt true then throwError "accepted a mismatched program"
  let schedule ← `(tactic| refine (iff_true_intro (vacuous unrelated
    Support.ledgerFuel validScriptContext (TxModels.TxM016.spend "sample")
    (by proveScheduledSignerExclusion unrelated))).2 ?_)
  if ← ContinuationCheck.checked schedule true then throwError "accepted a mismatched schedule"
  unless before == (← getGoals) && goal == (← getMainTarget) do
    throwError "a missed transition certificate changed the goal"

example : statement validScriptContext (ContinuationCheck.accepts unrelated Support.ledgerFuel)
    (ContinuationCheck.rejects unrelated Support.ledgerFuel) (TxModels.TxM016.spend "sample") := by
  unfold statement
  checkTransitionMiss
  intro p stake _ _ redirected
  exact False.elim (Support.acceptance_excludes_rejection unrelated _ Support.ledgerFuel
    (by rfl) redirected)

end Formal.Universal.Properties.UP007.Tests.Transition
