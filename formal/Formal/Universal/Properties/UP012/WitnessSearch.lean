import Formal.Universal.Support.SolverCertificate
import Formal.Universal.Properties.UP012.Definition
import Formal.Universal.TxModels.Definitions.TxM020

namespace Formal.Universal.Properties.UP012

open CardanoLedgerApi.V3 (ScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.CekMachine (State cekExecuteProgram)
open PlutusCore.UPLC.Term (Program)
open Formal.Universal.Support (noRawUnit trySolverCertificate signatoriesOf withSignatories rejectedWithin acceptance_excludes_rejection)
open Formal.Universal.TxModels.TxM016 (Leaves candidates)

private def key (n : Nat) : ByteString := ⟨String.mk (List.replicate 28 (Char.ofNat n))⟩

/-- Start the six signing actions with an unrelated signer before their required
    signers. The two receipt payments already admit a valid spend with one unrelated signer. -/
def removalCandidates : List Leaves :=
  let extended := candidates.map fun p => {p with signers := key 1 :: p.signers}
  let indexed := { candidates[3]'(by decide) with signers := [key 1] }
  let unordered := { candidates[4]'(by decide) with
    signers := [key 1]
    outputs := .two (.key (key 4)) 2000000 0 (.key (key 3)) }
  extended.set 3 indexed |>.set 4 unordered

def withoutFirstSigner (c : ScriptContext) : ScriptContext :=
  withSignatories c (signatoriesOf c).tail

private def isUnit : State → Bool
  | .Halt (.VCon .Unit) => true
  | _ => false

private theorem unitSound (s : State) (h : isUnit s = true) : s = .Halt (.VCon .Unit) := by
  unfold isUnit at h
  split at h <;> first | rfl | contradiction

/-- The full universal is false if both executions reach unit and every guard holds. -/
theorem acceptedRemoval_refutes {A : Type} (program : Program) (fuel : Nat)
    (valid : ScriptContext → Bool) (context : A → ScriptContext) (p : A)
    (hv : valid (context p) = true)
    (ha : cekExecuteProgram program [toTerm (context p)] fuel = .Halt (.VCon .Unit))
    (hs : signatoriesOf (context p) ≠ [])
    (hm : valid (withoutFirstSigner (context p)) = true)
    (hb : cekExecuteProgram program [toTerm (withoutFirstSigner (context p))] fuel = .Halt (.VCon .Unit)) :
    ¬ statement valid (fun c => cekExecuteProgram program [toTerm c] fuel = .Halt (.VCon .Unit))
      (fun c => rejectedWithin program [toTerm c] fuel) context :=
  fun claim => acceptance_excludes_rejection program _ fuel hb (claim p hv ha hs hm)

theorem premises_apply {A : Type} (valid : ScriptContext → Bool)
    (accepts : ScriptContext → Prop) (context : A → ScriptContext) (p : A)
    (hv : valid (context p) = true) (ha : accepts (context p))
    (hs : signatoriesOf (context p) ≠ []) (hm : valid (withoutFirstSigner (context p)) = true) :
    applicability valid accepts context :=
  ⟨p, hv, ha, hs, hm⟩

/-- Search an open two-payment subfamily only for positive evidence.
    The first signer is distinct from the payment model's existing signer. -/
private structure Payment where
  ownAda : Int
  fee : Int
  validFrom : Int
  firstAda : Int

private def Payment.leaves (p : Payment) : Leaves :=
  let base := TxModels.TxM016.twoKeyPayments p.ownAda p.fee p.validFrom p.firstAda
  { base with signers := key 1 :: base.signers }

private def payment (ctx : Leaves → ScriptContext) (p : Payment) := ctx p.leaves

private theorem paymentApplies (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop)
    (ctx : Leaves → ScriptContext) :
    applicability valid accepts (payment ctx) → applicability valid accepts ctx :=
  fun ⟨p, guards⟩ => ⟨p.leaves, guards⟩

private def surviving (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop)
    (ctx : Payment → ScriptContext) : Prop :=
  ∃ p, valid (ctx p) = true ∧ accepts (ctx p) ∧ signatoriesOf (ctx p) ≠ [] ∧
    valid (withoutFirstSigner (ctx p)) = true ∧ accepts (withoutFirstSigner (ctx p))

private theorem paymentRefutes (program : Program) (fuel : Nat) (valid : ScriptContext → Bool)
    (ctx : Leaves → ScriptContext)
    (w : surviving valid (fun c => cekExecuteProgram program [toTerm c] fuel = .Halt (.VCon .Unit)) (payment ctx)) :
    ¬ statement valid (fun c => cekExecuteProgram program [toTerm c] fuel = .Halt (.VCon .Unit))
      (fun c => rejectedWithin program [toTerm c] fuel) ctx := by
  obtain ⟨p, hv, ha, hs, hm, hb⟩ := w
  exact acceptedRemoval_refutes _ _ _ _ p.leaves hv ha hs hm hb

private theorem vacuousClaim {A : Type} (program : Program) (fuel : Nat)
    (valid : ScriptContext → Bool) (rejects : ScriptContext → Prop) (ctx : A → ScriptContext)
    (h : noRawUnit program fuel) :
    statement valid (fun c => cekExecuteProgram program [toTerm c] fuel = .Halt (.VCon .Unit)) rejects ctx :=
  fun _ _ accepted => False.elim (h _ accepted)

private theorem noApplicability {A : Type} (program : Program) (fuel : Nat)
    (valid : ScriptContext → Bool) (ctx : A → ScriptContext) (h : noRawUnit program fuel) :
    ¬ applicability valid (fun c => cekExecuteProgram program [toTerm c] fuel = .Halt (.VCon .Unit)) ctx :=
  fun ⟨_, _, accepted, _⟩ => h _ accepted

open Lean Elab Tactic Meta in
private def tryVacuity (isMain : Bool) : TacticM Bool := do
  let attempt ← if isMain then
    `(tactic| refine (iff_true_intro (vacuousClaim _ _ _ _ _ (by unfold noRawUnit; intro d; blaster))).2 ?_)
  else
    `(tactic| refine (iff_false_intro (noApplicability _ _ _ _ (by unfold noRawUnit; intro d; blaster))).2 ?_)
  let found ← trySolverCertificate attempt (if isMain then ``True else ``False)
    "UP-012 auxiliary nonacceptance proof"
  if found then logInfo "UP-012 shared proved no serialized input can reach unit"
  return found

open Lean Elab Tactic Meta in
/-- A concrete refutation rewrites the original statement to an equivalent
    false proposition. Applicability has its own independently checked witness. -/
elab "verifyUP012" : tactic => do
  let goal ← getMainTarget
  let isMain := goal.isForall
  let domain? := if let .forallE _ type _ _ := goal then some type
    else if goal.isAppOf ``Exists then goal.getAppArgs[0]? else none
  if let some domain := domain? then
    if ← isDefEq domain (mkConst ``Leaves) then
      for n in [:removalCandidates.length] do
        let i := Syntax.mkNumLit (toString n)
        let attempt ← if isMain then
          `(tactic| refine (iff_false_intro (acceptedRemoval_refutes _ _ _ _
            (removalCandidates[$i]'(by decide)) (by native_decide) (unitSound _ (by native_decide))
            (by native_decide) (by native_decide) (unitSound _ (by native_decide)))).2 ?_)
        else
          `(tactic| refine (iff_true_intro (premises_apply _ _ _
            (removalCandidates[$i]'(by decide)) (by native_decide) (unitSound _ (by native_decide))
            (by native_decide) (by native_decide))).2 ?_)
        let found ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
          evalTactic attempt
          let expected := if isMain then mkConst ``False else mkConst ``True
          unless ← isDefEq (← getMainTarget) expected do throwError "incomplete UP-012 witness"
        if found then
          if isMain then logInfo m!"UP-012 shared checked accepted signer removal {n}"
          else logInfo m!"UP-012 shared checked applicability witness {n}"
          evalTactic (← `(tactic| blaster))
          return
      let probe ← if isMain then
        `(tactic| refine (iff_false_intro (paymentRefutes _ _ _ _ (by unfold surviving; blaster))).2 ?_)
      else
        `(tactic| refine (iff_true_intro (paymentApplies _ _ _ (by unfold applicability; blaster))).2 ?_)
      if ← trySolverCertificate probe (if isMain then ``False else ``True) "UP-012 auxiliary payment proof" then
        if isMain then logInfo "UP-012 shared proved an accepted removal on symbolic payments"
        else logInfo "UP-012 shared proved applicability on symbolic payments"
        evalTactic (← `(tactic| blaster))
        return
      unless ← tryVacuity isMain do
        logInfo "UP-012 shared searching the original full model"
  evalTactic (← `(tactic| blaster))

end Formal.Universal.Properties.UP012
