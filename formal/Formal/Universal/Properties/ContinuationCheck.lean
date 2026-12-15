import Blaster
import Formal.Universal.TxModels.ContinuationGuards
import Formal.Universal.TxModels.Definitions.TxM022

namespace Formal.Universal.Properties.ContinuationCheck

open CardanoLedgerApi.IsData.Class (toTerm)
open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (State initialState applyParams cekExecuteProgram)
open TxModels
open Support (runFor rejectedWithin acceptance_excludes_rejection)
open Support.Continuations (redirectContinuations)

/-- Concrete search inputs only. The original model quantifiers are unchanged. -/
def bytes (n b : Nat) : ByteString := ⟨String.mk (List.replicate n (Char.ofNat b))⟩

def claim (hash : ByteString) : TxM007.ClaimLeaves := {
  beneficiary := bytes 28 3, locker := bytes 28 4, name := bytes 1 1
  total := 10, start := 0, finish := 100, recovery := 200
  script := hash, prevTx := bytes 32 10, txId := bytes 32 11
  scriptAda := 3000000, feeInputAda := 2000000, keptAda := 2000000
  kept := 5, fee := 200000, now := 50, signer := bytes 28 3 }

def claimWide (hash : ByteString) : TxM021.Leaves .claimWide :=
  let p := claim hash
  let dest := SpendingShape.Destination.continuation (TxM018.vestingClaim p).datum
  (p, .two dest p.keptAda p.kept dest)

def rotate : TxM021.Rotate :=
  let key := bytes 28
  let next := PlutusCore.Data.Data.Constr 0 [.B (key 3), .B (key 6), .B (key 5)]
  { first := key 3, second := key 4, third := key 5, outgoing := key 4, incoming := key 6
    signers := [key 3, key 4, key 5, key 6]
    outputs := .two (.stakedContinuation next (key 9)) 2500000 0 (.continuation next) }

def accepts (program : Program) (fuel : Nat) (ctx : ScriptContext) :=
  cekExecuteProgram program [toTerm ctx] fuel = .Halt (.VCon .Unit)

def rejects (program : Program) (fuel : Nat) (ctx : ScriptContext) :=
  rejectedWithin program [toTerm ctx] fuel

def isUnit : State → Bool
  | .Halt (.VCon .Unit) => true
  | _ => false

theorem unitSound (s : State) (h : isUnit s = true) : s = .Halt (.VCon .Unit) := by
  unfold isUnit at h
  split at h <;> first | rfl | contradiction

/-- Only an explicit error suffices for this witness search. Other rejection
    outcomes remain available to the original fallback check. -/
def errors (program : Program) (fuel : Nat) (ctx : ScriptContext) : Bool :=
  let .Program _ body := program
  match runFor (initialState (applyParams body [toTerm ctx])) fuel with
  | some .Error => true
  | _ => false

theorem errorSound (program : Program) (fuel : Nat) (ctx : ScriptContext)
    (h : errors program fuel ctx = true) : rejects program fuel ctx := by
  cases program
  unfold errors at h
  unfold rejects rejectedWithin
  split at h <;> simp_all
  all_goals split at h <;> simp_all

open Lean Elab Tactic Meta

/-- Accept a reduction only when the proof discharges the original proposition
    up to one constant truth value. Otherwise resume the unmodified goal. -/
def checked (proof : Syntax) (truth : Bool) : TacticM Bool := do
  let before ← saveState
  let ok ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
    evalTactic proof
    let [g] ← getUnsolvedGoals | throwError "unfinished continuation proof"
    unless ← isDefEq (← g.getType) (mkConst (if truth then ``True else ``False)) do
      throwError "unexpected continuation proof result"
  unless ok do before.restore
  return ok

/-- Select a proof attempt by the model's domain. The checked proof itself
    must match the generated program, bound, context and full proposition. -/
private def tryProfile (vacuous excluded refuted witnessed : Name) : TacticM Bool := do
  let goal ← getMainTarget
  let main := goal.isForall
  let some domain := (if let .forallE _ t _ _ := goal then some t else goal.getAppArgs[0]?)
    | return false
  unless domain.isAppOf ``TxM021.Leaves do return false
  let some part := domain.appArg!.constName? | return false
  let ns ← getCurrNamespace
  let program := mkIdent (ns ++ `program)
  let hash := mkIdent (ns ++ `targetScriptHash)
  let candidate? ← match part with
    | ``TxM021.Profile.claim => some <$> `(term| claim $hash)
    | ``TxM021.Profile.claimWide => some <$> `(term| claimWide $hash)
    | ``TxM021.Profile.rotate => some <$> `(term| rotate)
    | _ => pure none
  if let some candidate := candidate? then
    let lemma := mkIdent (if main then refuted else witnessed)
    let proof ← `(term| $lemma $program _ _ _ $candidate (by native_decide))
    let attempt ← if main then `(tactic| refine (iff_false_intro $proof).2 ?_)
      else `(tactic| refine (iff_true_intro $proof).2 ?_)
    if ← checked attempt (!main) then
      logInfo m!"Continuation checked on {part}"
      return true
    return false
  let guard ← match part with
    | ``TxM021.Profile.spend => `(term| ContinuationGuards.vault $hash)
    | ``TxM021.Profile.cancel =>
      let some info := (← getEnv).find? (ns ++ `scriptHashHex) | return false
      let reference := Workflow.Preparation.Program.scriptHashHex Artifacts.LinearVesting.referenceCompiledCode
      if info.value? == reference.toOption.map mkStrLit then
        `(term| ContinuationGuards.referenceCancel $hash)
      else `(term| ContinuationGuards.exampleCancel $hash)
    | ``TxM021.Profile.update => `(term| ContinuationGuards.update $hash)
    | ``TxM021.Profile.ratify => `(term| ContinuationGuards.ratify $hash)
    | ``TxM021.Profile.indexed => `(term| ContinuationGuards.indexed $program _ $hash)
    | ``TxM021.Profile.unordered => `(term| ContinuationGuards.unordered $program _ $hash)
    | _ => return false
  let close := mkIdent (if main then vacuous else excluded)
  let proof ← `(term| $close $program _ _ _ $guard)
  let reduction ← if main then `(tactic| set_option maxRecDepth 8192 in refine (iff_true_intro $proof).2 ?_)
    else `(tactic| set_option maxRecDepth 8192 in refine (iff_false_intro $proof).2 ?_)
  if ← checked reduction main then
    logInfo m!"Continuation redirect guard proved unreachable on {part}"
    return true
  return false

/-- Reduce only the dependent TxM-022 wrapper before full symbolic
    evaluation. The original context family, parameters and guards remain
    definitionally equal. Blaster cannot translate the profile eliminator. -/
def unfoldProfile : TacticM Unit := do
  let context := mkIdent ((← getCurrNamespace) ++ `context)
  let _ ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
    evalTactic (← `(tactic| dsimp only [$context:term, TxM022.context]))

def verify (vacuous excluded refuted witnessed : Name) : TacticM Unit := do
  unless ← tryProfile vacuous excluded refuted witnessed do
    unfoldProfile
    logInfo "Continuation checking the original full goal"
  evalTactic (← `(tactic| blaster))

end Formal.Universal.Properties.ContinuationCheck
