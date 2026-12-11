import Blaster
import Formal.Universal.Properties.UP013.Vacuity
import Formal.Universal.TxModels.Definitions.TxM018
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
private def payment (ctx : Leaves → ScriptContext) (p : PaymentAmounts) : ScriptContext := ctx p.leaves

private theorem paymentApplies (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop) (ctx : Leaves → ScriptContext) :
    applicability valid accepts (payment ctx) → applicability valid accepts ctx :=
  fun ⟨p, h⟩ => ⟨p.leaves, h⟩

private def surviving {A} (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop) (ctx : A → ScriptContext) : Prop :=
  ∃ p, valid (ctx p) = true ∧ accepts (ctx p) ∧ valid (withRange (ctx p) rangeAlways) = true ∧
    accepts (withRange (ctx p) rangeAlways)

/-- A surviving range replacement in the payment subfamily refutes the original claim. -/
private theorem paymentRefutes (program : Program) (fuel : Nat) (valid : ScriptContext → Bool) (ctx : Leaves → ScriptContext)
    (w : surviving valid (fun c => cekExecuteProgram program [toTerm c] fuel = .Halt (.VCon .Unit)) (payment ctx)) :
    ¬ statement valid (fun c => cekExecuteProgram program [toTerm c] fuel = .Halt (.VCon .Unit))
      (fun c => rejectedWithin program [toTerm c] fuel) ctx := by
  obtain ⟨p, hv, ha, hm, hb⟩ := w
  exact acceptedUnbounded_refutes _ _ _ _ p.leaves hv ha hm hb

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

open Lean Elab Tactic Meta in
private def checkedResidual (attempt : Syntax) (expected : Name) : TacticM Bool := do
  let before ← saveState
  let found ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
    evalTactic attempt
    let [residual] ← getUnsolvedGoals | throwError "incomplete range witness"
    unless ← isDefEq (← residual.getType) (mkConst expected) do throwError "incorrect range witness"
  unless found do before.restore
  return found

private inductive CandidateResult where
  | miss
  | applicable
  | refuted

open Lean Elab Tactic Meta in
/-- Check the three applicability premises once. A failed mutation proof restores
    the universal goal while preserving the accepted original's candidate index in the caller. -/
private def tryRefutation (i : TSyntax `term) : TacticM CandidateResult := do
  let before ← saveState
  let applicable ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
    evalTactic (← `(tactic| refine (iff_false_intro (acceptedUnbounded_refutes _ _ _ _
      (candidates[$i]'(by decide)) (by native_decide) (unitSound _ (by native_decide))
      (by native_decide) (unitSound _ ?_))).2 ?_))
    let [_, residual] ← getUnsolvedGoals | throwError "incomplete applicability witness"
    unless ← isDefEq (← residual.getType) (mkConst ``False) do throwError "incorrect residual"
  if applicable then
    if ← checkedResidual (← `(tactic| native_decide)) ``False then return .refuted
  before.restore
  return if applicable then .applicable else .miss

open Lean Elab Tactic Meta in
/-- Qualified counterexamples and applicability proofs apply to the original
    shared-family goals. An unsuccessful candidate leaves the goal for Blaster. -/
elab "verifyUP013" : tactic => do
  let goal ← getMainTarget
  let isMain := goal.isForall
  let domain? := if let .forallE _ type _ _ := goal then some type
    else if goal.isAppOf ``Exists then goal.getAppArgs[0]? else none
  if let some domain := domain? then
    if ← isDefEq domain (mkApp (mkConst ``TxModels.TxM018.Leaves) (mkConst ``TxModels.TxM018.Profile.shared)) then
      let mut acceptedCandidate : Option Nat := none
      for n in [:candidates.length] do
        let i := Syntax.mkNumLit (toString n)
        if isMain then
          match ← tryRefutation i with
          | .miss => pure ()
          | .applicable => acceptedCandidate := acceptedCandidate.orElse (fun _ => some n)
          | .refuted =>
            logInfo m!"UP-013 shared checked accepted range replacement {n}"
            evalTactic (← `(tactic| blaster))
            return
        else
          let attempt ← `(tactic| refine (iff_true_intro (premises_apply _ _ _
            (candidates[$i]'(by decide)) (by native_decide) (unitSound _ (by native_decide))
            (by native_decide))).2 ?_)
          if ← checkedResidual attempt ``True then
            logInfo m!"UP-013 shared checked applicability witness {n}"
            evalTactic (← `(tactic| blaster))
            return

      if isMain then
        let cert ← `(tactic| refine (iff_true_intro (uniformPrefixError _ _ 512 _ _ _ (by decide)
          (by intro p; set_option maxRecDepth 8192 in rfl))).2 ?_)
        if ← checkedResidual cert ``True then
          logInfo "UP-013 shared verified uniform range-replacement CEK error within 512 steps"
          evalTactic (← `(tactic| blaster))
          return
      let probe ← if isMain then
        `(tactic| refine (iff_false_intro (paymentRefutes _ _ _ _ (by unfold surviving; blaster))).2 ?_)
      else
        `(tactic| refine (iff_true_intro (paymentApplies _ _ _ (by unfold applicability; blaster))).2 ?_)
      if ← trySolverCertificate probe (if isMain then ``False else ``True) "UP-013 auxiliary payment proof" then
        if isMain then logInfo "UP-013 shared proved a surviving range replacement on symbolic payments"
        else logInfo "UP-013 shared proved applicability on symbolic payments"
        evalTactic (← `(tactic| blaster))
        return
      if let some n := acceptedCandidate then
        logInfo m!"UP-013 shared skipped nonacceptance proof: native candidate {n} reaches unit on the original context"
      else if ← tryRangeVacuity isMain then
        evalTactic (← `(tactic| blaster))
        return
      logInfo "UP-013 shared searching the original full model"
  evalTactic (← `(tactic| blaster))

end Formal.Universal.Properties.UP013
