import Formal.Universal.Properties.UP013.VestingRange.SharedVesting

namespace Formal.Universal.Properties.UP013.VestingRange

inductive Action where
  | claim
  | cancel

open Lean Meta Elab Tactic in
private def rewriteArgument (application : Expr) (index : Nat) (proof : Expr) : MetaM (Expr × Expr) := do
  let args := application.getAppArgs
  let some original := args[index]? | throwError "expected an application with argument {index}"
  let some (_, _, replacement) := (← inferType proof).eq? | throwError "expected an equality"
  let replace := fun arg => mkAppN application.getAppFn (args.set! index arg)
  withLocalDeclD `x (← inferType original) fun x => do
    return (replace replacement, ← mkCongrArg (← mkLambdaFVars #[x] (replace x)) proof)

-- Reduce to the next symbolic test, rewrite its Boolean result by congruence
-- in the surrounding evaluator, and resume reduction. Each rewrite is checked.
open Lean Meta Elab Tactic in
private def rewriteGuard (supplied : Option Syntax) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let some (_, lhs, rhs) := (← goal.getType).eq? | throwError "expected equality of executions"
  let execution ← withTransparency .all <| whnf lhs
  let step := execution.getAppArgs[0]!
  let state := step.getAppArgs[1]!
  let branch := state.getAppArgs[1]!
  let guard := branch.getAppArgs[1]!
  let h ← match supplied with
    | none => mkAppM ``beq_self_eq_true #[guard.getAppArgs[0]!]
    | some stx => Term.elabTerm stx none
  let some (_, test, _) := (← inferType h).eq? | throwError "expected a Boolean equality"
  unless ← isDefEq test guard do throwError "supplied equality does not match the current guard"
  let (_, h) ← rewriteArgument branch 1 h
  let (_, h) ← rewriteArgument state 1 h
  let (_, h) ← rewriteArgument step 1 h
  let (next, h) ← rewriteArgument execution 0 h
  let remaining ← mkFreshExprSyntheticOpaqueMVar (← mkEq next rhs)
  goal.assign (← mkEqTrans h remaining)
  replaceMainGoal [remaining.mvarId!]

elab "vesting_guard_refl" : tactic => rewriteGuard none
elab "vesting_guard " h:term : tactic => rewriteGuard (some h)

end Formal.Universal.Properties.UP013.VestingRange
