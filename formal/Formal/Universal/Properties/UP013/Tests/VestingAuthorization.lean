import Formal.Universal.Properties.UP013.Tests.SharedVesting
import Formal.Universal.Workflow.Preparation.Program

namespace Formal.Universal.Properties.UP013.Tests.VestingAuthorization

open CardanoLedgerApi.V3 (ScriptContext validScriptContext)
open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open PlutusCore.UPLC.CekMachine (State)
open TxModels.TxM016 (Leaves candidates)
open SharedVesting (Artifact start shared accepts rejects rejectsOfError)
open Support (ledgerFuel runFor)

inductive Action where
  | claim
  | cancel

/-- The active key comes first. All other shared-model leaves, including the
    remaining signers, come from `leaves`. Unread datum fields stay arbitrary. -/
structure Inputs where
  leaves : Leaves
  key : ByteString
  tag : Int
  otherCredential : Data
  assets : Data
  credentialTail : List Data
  datumTail : List Data
  startTime : Int
  endTime : Int
  recoveryTime : Int

def context (hash : ByteString) (action : Action) (p : Inputs) : ScriptContext :=
  let active := Data.Constr 0 (.B p.key :: p.credentialTail)
  let times := .I p.startTime :: .I p.endTime ::
    (match action with | .claim => p.datumTail | .cancel => .I p.recoveryTime :: p.datumTail)
  let fields := match action with
    | .claim => active :: p.otherCredential :: p.assets :: times
    | .cancel => p.otherCredential :: active :: p.assets :: times
  let redeemer := match action with | .claim => Data.Constr 0 [] | .cancel => .Constr 1 []
  shared hash { p.leaves with datum := .Constr p.tag fields, redeemer, signers := p.key :: p.leaves.signers }

def errorBound : Action → Nat
  | .claim => 1100
  | .cancel => 933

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

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
theorem keyFirstError (a : Artifact) (hash : ByteString) (action : Action) (p : Inputs) :
    runFor (start a (withRange (context hash action p) rangeAlways)) (errorBound action) = some .Error := by
  cases action with
  | claim =>
    cases a <;> vesting_guard_refl <;> vesting_guard_refl <;>
      cases h : decide (p.startTime < p.endTime) <;> vesting_guard h <;> rfl
  | cancel =>
    cases a <;> vesting_guard_refl
    all_goals
      cases h : decide (p.startTime < p.endTime) <;> vesting_guard h
      · rfl
      · cases k : decide (p.endTime < p.recoveryTime) <;> vesting_guard k <;> rfl

theorem keyFirstProperty (a : Artifact) (hash : ByteString) (action : Action) :
    statement validScriptContext (accepts a ledgerFuel) (rejects a ledgerFuel) (context hash action) := by
  intro p _ _ _
  exact rejectsOfError (keyFirstError a hash action p) (by cases action <;> decide)

private def bytes (n : Nat) : ByteString := ⟨String.mk (List.replicate 28 (Char.ofNat n))⟩

private def witness (action : Action) : Inputs :=
  let (leaves, key, other, assets, tail) := match action with
    | .claim =>
      let tokenName : ByteString := ⟨String.mk [Char.ofNat 1]⟩
      ({candidates[1]'(by decide) with signers := [bytes 4]}, bytes 3, bytes 4,
       Data.List [.Constr 0 [.B TxModels.Vesting.vestedPolicy, .B tokenName, .I 10]], [Data.I 200])
    | .cancel => ({candidates[2]'(by decide) with signers := []}, bytes 4, bytes 3, .List [], [])
  { leaves, key, tag := 0, otherCredential := .Constr 0 [.B other], assets,
    credentialTail := [], datumTail := tail, startTime := 0, endTime := 100, recoveryTime := 200 }

/-- Use the same script-hash calculation as the installed workflow. -/
def targetHash (a : Artifact) : ByteString := Id.run do
  let code := match a with
    | .reference => TxModels.Artifacts.LinearVesting.referenceCompiledCode
    | .example => TxModels.Artifacts.LinearVesting.aiken1121CompiledCode
  let .ok hex := Workflow.Preparation.Program.scriptHashHex code | panic! "invalid pinned vesting script"
  let some raw := PlutusCore.UPLC.ScriptEncoding.Internal.hexStringToString hex.data []
    | panic! "invalid script hash"
  return ⟨String.mk raw⟩

private def isUnit : State → Bool
  | .Halt (.VCon .Unit) => true
  | _ => false

private theorem unitOfBool (s : State) (h : isUnit s = true) : s = .Halt (.VCon .Unit) := by
  unfold isUnit at h
  split at h <;> first | rfl | contradiction

theorem keyFirstApplicable (a : Artifact) (action : Action) :
    applicability validScriptContext (accepts a ledgerFuel) (context (targetHash a) action) := by
  refine ⟨witness action, ?_⟩
  cases a <;> cases action <;>
    exact ⟨by native_decide, unitOfBool _ (by native_decide), by native_decide⟩

end Formal.Universal.Properties.UP013.Tests.VestingAuthorization
