import Blaster
import Formal.Universal.Properties.UP013.Vacuity
import Formal.Universal.TxModels.Definitions.TxM024
import Formal.Universal.Support.Execution

namespace Formal.Universal.Properties.UP013

open CardanoLedgerApi.V3 (ScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.CekMachine (State cekExecuteProgram initialState applyParams)
open PlutusCore.UPLC.Term (Program)
open Formal.Universal.Support (runFor rejectedWithin acceptance_excludes_rejection trySolverCertificate)
open Formal.Universal.TxModels.TxM016 (Leaves candidates twoKeyPayments)

private def isUnit : State → Bool
  | .Halt (.VCon .Unit) => true
  | _ => false

private theorem unitSound (s : State) (h : isUnit s = true) : s = .Halt (.VCon .Unit) := by
  unfold isUnit at h
  split at h <;> first | rfl | contradiction

/-- A model-valid accepted baseline and a valid range replacement that still
    reaches unit falsify the full range-rejection obligation at the given fuel. -/
theorem acceptedUnbounded_refutes {A : Type} (program : Program) (fuel : Nat)
    (valid : ScriptContext → Bool) (context : A → ScriptContext) (p : A)
    (hv : valid (context p) = true)
    (ha : cekExecuteProgram program [toTerm (context p)] fuel = .Halt (.VCon .Unit))
    (hm : valid (withRange (context p) rangeAlways) = true)
    (hb : cekExecuteProgram program [toTerm (withRange (context p) rangeAlways)] fuel =
      .Halt (.VCon .Unit)) :
    ¬ statement valid (fun c => cekExecuteProgram program [toTerm c] fuel = .Halt (.VCon .Unit))
      (fun c => rejectedWithin program [toTerm c] fuel) context :=
  fun claim => acceptance_excludes_rejection program _ fuel hb (claim p hv ha hm)

theorem premises_apply {A : Type} (valid : ScriptContext → Bool)
    (accepts : ScriptContext → Prop) (context : A → ScriptContext) (p : A)
    (hv : valid (context p) = true) (ha : accepts (context p))
    (hm : valid (withRange (context p) rangeAlways) = true) :
    applicability valid accepts context :=
  ⟨p, hv, ha, hm⟩

private structure PaymentAmounts where
  ownAda : Int
  fee : Int
  validFrom : Int
  firstAda : Int

private def PaymentAmounts.leaves (p : PaymentAmounts) : Leaves := twoKeyPayments p.ownAda p.fee p.validFrom p.firstAda
/-- The same symbolic payments remain available on the open-ended subfamily. -/
private def payment {A : Type} (ctx : A → ScriptContext) (embed : Leaves → A)
    (p : PaymentAmounts) : ScriptContext := ctx (embed p.leaves)

private theorem paymentApplies {A : Type} (valid : ScriptContext → Bool)
    (accepts : ScriptContext → Prop) (ctx : A → ScriptContext) (embed : Leaves → A) :
    applicability valid accepts (payment ctx embed) → applicability valid accepts ctx :=
  fun ⟨p, h⟩ => ⟨embed p.leaves, h⟩

private def surviving {A} (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop) (ctx : A → ScriptContext) : Prop :=
  ∃ p, valid (ctx p) = true ∧ accepts (ctx p) ∧ valid (withRange (ctx p) rangeAlways) = true ∧
    accepts (withRange (ctx p) rangeAlways)

/-- A surviving range replacement in the payment subfamily refutes the original claim. -/
private theorem paymentRefutes {A : Type} (program : Program) (fuel : Nat)
    (valid : ScriptContext → Bool) (ctx : A → ScriptContext) (embed : Leaves → A)
    (w : surviving valid (fun c => cekExecuteProgram program [toTerm c] fuel = .Halt (.VCon .Unit)) (payment ctx embed)) :
    ¬ statement valid (fun c => cekExecuteProgram program [toTerm c] fuel = .Halt (.VCon .Unit))
      (fun c => rejectedWithin program [toTerm c] fuel) ctx := by
  obtain ⟨p, hv, ha, hm, hb⟩ := w
  exact acceptedUnbounded_refutes _ _ _ _ (embed p.leaves) hv ha hm hb

private theorem extendError (s : State) (n extra : Nat) (h : runFor s n = some .Error) :
    runFor s (n+extra) = some .Error := by
  induction n generalizing s with
  | zero => cases s <;> simp_all only [Nat.zero_add, runFor] <;> contradiction
  | succ n ih => cases s <;> simp_all only [Nat.succ_add, runFor]

private def start (program : Program) (c : ScriptContext) : State :=
  let .Program _ body := program
  initialState (applyParams body [toTerm c])

/-- Uniform explicit CEK error on all mutations lifts from an early terminal to the registered bound. -/
private theorem uniformPrefixError {A} (program : Program) (fuel prefixFuel : Nat) (valid : ScriptContext → Bool)
    (accepts : ScriptContext → Prop) (ctx : A → ScriptContext) (enough : prefixFuel ≤ fuel)
    (halted : ∀ p, runFor (start program (withRange (ctx p) rangeAlways)) prefixFuel = some .Error) :
    statement valid accepts (fun c => rejectedWithin program [toTerm c] fuel) ctx := by
  intro p _ _ _
  have atFuel := extendError _ _ (fuel-prefixFuel) (halted p)
  rw [show prefixFuel + (fuel-prefixFuel) = fuel by omega] at atFuel
  cases program with
  | Program _ body =>
    simp only [rejectedWithin]
    simp only [start] at atFuel
    rw [atFuel]
    trivial

abbrev checkedResidual := Support.tryReduction

private inductive CandidateResult where
  | miss
  | applicable
  | refuted

open Lean Elab Tactic Meta in
/-- Check the three applicability premises once. A failed mutation proof restores
    the universal goal while preserving the accepted original's candidate index in the caller. -/
private def tryRefutation (candidate : TSyntax `term) : TacticM CandidateResult := do
  let before ← saveState
  let applicable ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
    evalTactic (← `(tactic| refine (iff_false_intro (acceptedUnbounded_refutes _ _ _ _
      $candidate (by native_decide) (unitSound _ (by native_decide))
      (by native_decide) (unitSound _ ?_))).2 ?_))
    if (← getThe Core.State).messages.hasErrors then throwError "invalid applicability proof"
    let [_, residual] ← getUnsolvedGoals | throwError "incomplete applicability witness"
    unless ← isDefEq (← residual.getType) (mkConst ``False) do throwError "incorrect residual"
  if applicable then
    if ← checkedResidual (← `(tactic| native_decide)) ``False then return .refuted
  before.restore
  return if applicable then .applicable else .miss

open Lean Elab Tactic Meta in
/-- Check the selected spending domain. The symbolic subfamily can witness
    applicability or refute the rule, but it cannot prove the universal. -/
def checkRange (timed : Bool) (count : Nat) (candidateAt : Nat → TacticM Term)
    (tryReplacementError : TacticM Bool) (tryRecord : Bool → TacticM Bool := fun _ => pure false) :
    TacticM Unit := do
  let profile := if timed then "timed" else "shared"
  let goal ← getMainTarget
  let isMain := goal.isForall
  let domain? := if let .forallE _ type _ _ := goal then some type
    else if goal.isAppOf ``Exists then goal.getAppArgs[0]? else none
  if let some domain := domain? then
    if ← isDefEq domain (mkConst (if timed then ``TxModels.TxM023.Leaves else ``Leaves)) then
      let mut acceptedCandidate : Option Nat := none
      for n in [:count] do
        let candidate ← candidateAt n
        if isMain then
          match ← tryRefutation candidate with
          | .miss => pure ()
          | .applicable => acceptedCandidate := acceptedCandidate.orElse (fun _ => some n)
          | .refuted =>
            logInfo m!"UP-013 {profile} checked accepted range replacement {n}"
            evalTactic (← `(tactic| blaster))
            return
        else
          let attempt ← `(tactic| refine (iff_true_intro (premises_apply _ _ _
            $candidate (by native_decide) (unitSound _ (by native_decide))
            (by native_decide))).2 ?_)
          if ← checkedResidual attempt ``True then
            logInfo m!"UP-013 {profile} checked applicability witness {n}"
            evalTactic (← `(tactic| blaster))
            return

      if isMain then
        let errorAt ← if timed then
          `(term| (by rintro ⟨p, _ | n⟩ <;> set_option maxRecDepth 8192 in rfl))
        else `(term| (by intro p; set_option maxRecDepth 8192 in rfl))
        let cert ← `(tactic| refine (iff_true_intro
          (uniformPrefixError _ _ 512 _ _ _ (by decide) $errorAt)).2 ?_)
        if ← checkedResidual cert ``True then
          logInfo m!"UP-013 {profile} verified uniform range-replacement CEK error within 512 steps"
          evalTactic (← `(tactic| blaster))
          return
        if acceptedCandidate.isSome then
          if ← tryReplacementError then
            logInfo "UP-013 timed proved explicit error on the unbounded replacement"
            evalTactic (← `(tactic| blaster))
            return
      if timed && acceptedCandidate.isNone then
        if ← tryRecord isMain then
          evalTactic (← `(tactic| blaster))
          return
      let embed ← if timed then `(term| fun p => TxModels.TxM023.Leaves.mk p none)
                   else `(term| id)
      -- Symbolic payments use only the original open-ended inputs.
      -- Reduce the embedding before Blaster sees the optional upper bound.
      let alias := (← getCurrNamespace) ++ `spend
      let solve ← if timed && (← getEnv).contains alias then do
          let spend := mkIdent alias
          `(tactic| (dsimp only [payment, $spend:term, TxModels.TxM024.spend, TxModels.TxM023.spend]
                     blaster))
        else `(tactic| blaster)
      let probe ← if isMain then
        `(tactic| refine (iff_false_intro (paymentRefutes _ _ _ _ $embed (by unfold surviving; $solve:tactic))).2 ?_)
      else
        `(tactic| refine (iff_true_intro (paymentApplies _ _ _ $embed (by unfold applicability; $solve:tactic))).2 ?_)
      if ← trySolverCertificate probe (if isMain then ``False else ``True) "UP-013 auxiliary payment proof" then
        if isMain then logInfo m!"UP-013 {profile} proved a surviving range replacement on symbolic payments"
        else logInfo m!"UP-013 {profile} proved applicability on symbolic payments"
        evalTactic (← `(tactic| blaster))
        return
      if let some n := acceptedCandidate then
        logInfo m!"UP-013 {profile} skipped nonacceptance proof: native candidate {n} reaches unit on the original context"
      else if ← tryRangeVacuity isMain profile then
        evalTactic (← `(tactic| blaster))
        return
      logInfo m!"UP-013 {profile} searching the original full model"
  evalTactic (← `(tactic| blaster))

open Lean Elab Tactic in
elab "verifyUP013" : tactic =>
  checkRange false candidates.length (fun n => do
    let i := Syntax.mkNumLit (toString n)
    `(term| (candidates[$i]'(by decide)))) (pure false)

end Formal.Universal.Properties.UP013
