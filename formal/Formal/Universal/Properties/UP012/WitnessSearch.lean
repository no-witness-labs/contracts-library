import Formal.Universal.Support.SolverCertificate
import Formal.Universal.Properties.SpendingSearch
import Formal.Universal.Properties.UP012.Definition
import Formal.Universal.TxModels.Definitions.TxM024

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

private def openEnded (p : Leaves) : TxModels.TxM023.Leaves := ⟨p, none⟩

/-- Keep all eight original indices. Extra search points come from the spending
    schema. Both contexts must pass the original guards independently. -/
def timedRemovalCandidates (tags : List Nat) : List TxModels.TxM023.Leaves :=
  let extra := (SpendingSearch.candidates tags).drop candidates.length
  removalCandidates.map openEnded ++ extra.map fun p =>
    {p with base := {p.base with signers := key 1 :: p.base.signers}}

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

private def payment {A : Type} (embed : Leaves → A) (ctx : A → ScriptContext) (p : Payment) :=
  ctx (embed p.leaves)

private theorem paymentApplies {A : Type} (embed : Leaves → A) (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop)
    (ctx : A → ScriptContext) :
    applicability valid accepts (payment embed ctx) → applicability valid accepts ctx :=
  fun ⟨p, guards⟩ => ⟨embed p.leaves, guards⟩

private def surviving (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop)
    (ctx : Payment → ScriptContext) : Prop :=
  ∃ p, valid (ctx p) = true ∧ accepts (ctx p) ∧ signatoriesOf (ctx p) ≠ [] ∧
    valid (withoutFirstSigner (ctx p)) = true ∧ accepts (withoutFirstSigner (ctx p))

private theorem paymentRefutes {A : Type} (embed : Leaves → A) (program : Program) (fuel : Nat) (valid : ScriptContext → Bool)
    (ctx : A → ScriptContext)
    (w : surviving valid (fun c => cekExecuteProgram program [toTerm c] fuel = .Halt (.VCon .Unit)) (payment embed ctx)) :
    ¬ statement valid (fun c => cekExecuteProgram program [toTerm c] fuel = .Halt (.VCon .Unit))
      (fun c => rejectedWithin program [toTerm c] fuel) ctx := by
  obtain ⟨p, hv, ha, hs, hm, hb⟩ := w
  exact acceptedRemoval_refutes _ _ _ _ (embed p.leaves) hv ha hs hm hb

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
private def tryVacuity (profile : String) (isMain : Bool) : TacticM Bool := do
  let attempt ← if isMain then
    `(tactic| refine (iff_true_intro (vacuousClaim _ _ _ _ _ (by unfold noRawUnit; intro d; blaster))).2 ?_)
  else
    `(tactic| refine (iff_false_intro (noApplicability _ _ _ _ (by unfold noRawUnit; intro d; blaster))).2 ?_)
  let found ← trySolverCertificate attempt (if isMain then ``True else ``False)
    "UP-012 auxiliary nonacceptance proof"
  if found then logInfo m!"UP-012 {profile} proved no serialized input can reach unit"
  return found

open Lean Elab Tactic Meta in
/-- A concrete refutation rewrites the original statement to an equivalent
    false proposition. Applicability has its own independently checked witness. -/
elab "verifyUP012" tags:num* : tactic => do
  let goal ← getMainTarget
  let isMain := goal.isForall
  let domain? := if let .forallE _ type _ _ := goal then some type
    else if goal.isAppOf ``Exists then goal.getAppArgs[0]? else none
  if let some domain := domain? then
    -- The generator appends the same numeric hints to every component.
    -- Only the timed profile consumes them. Narrow domains go straight to Blaster.
    let timed ← isDefEq domain (mkConst ``TxModels.TxM023.Leaves)
    if timed || (← isDefEq domain (mkConst ``Leaves)) then
      let profile := if timed then "timed" else "shared"
      let hints := tags.toList.map (·.getNat)
      let inputs := quote hints
      let count := if timed then (timedRemovalCandidates hints).length else removalCandidates.length
      for n in [:count] do
        let i := Syntax.mkNumLit (toString n)
        let candidate ← if timed then `(term| (timedRemovalCandidates $inputs)[$i]'(by decide))
          else `(term| removalCandidates[$i]'(by decide))
        let attempt ← if isMain then
          `(tactic| refine (iff_false_intro (acceptedRemoval_refutes _ _ _ _
            $candidate (by native_decide) (unitSound _ (by native_decide))
            (by native_decide) (by native_decide) (unitSound _ (by native_decide)))).2 ?_)
        else
          `(tactic| refine (iff_true_intro (premises_apply _ _ _
            $candidate (by native_decide) (unitSound _ (by native_decide))
            (by native_decide) (by native_decide))).2 ?_)
        let found ← Support.tryReduction attempt (if isMain then ``False else ``True)
        if found then
          if isMain then logInfo m!"UP-012 {profile} checked accepted signer removal {n}"
          else logInfo m!"UP-012 {profile} checked applicability witness {n}"
          evalTactic (← `(tactic| blaster))
          return
      let embed ← if timed then `(term| openEnded) else `(term| (id : Leaves → Leaves))
      -- Symbolic payments use only the original open-ended inputs.
      -- Reduce the embedding before Blaster sees the optional upper bound.
      let alias := (← getCurrNamespace) ++ `spend
      let solve ← if timed && (← getEnv).contains alias then do
          let spend := mkIdent alias
          `(tactic| (dsimp only [payment, openEnded, $spend:term, TxModels.TxM024.spend, TxModels.TxM023.spend]
                     blaster))
        else `(tactic| blaster)
      let probe ← if isMain then
        `(tactic| refine (iff_false_intro (paymentRefutes $embed _ _ _ _ (by unfold surviving; $solve:tactic))).2 ?_)
      else
        `(tactic| refine (iff_true_intro (paymentApplies $embed _ _ _ (by unfold applicability; $solve:tactic))).2 ?_)
      if ← trySolverCertificate probe (if isMain then ``False else ``True) "UP-012 auxiliary payment proof" then
        if isMain then logInfo m!"UP-012 {profile} proved an accepted removal on symbolic payments"
        else logInfo m!"UP-012 {profile} proved applicability on symbolic payments"
        evalTactic (← `(tactic| blaster))
        return
      unless ← tryVacuity profile isMain do
        logInfo m!"UP-012 {profile} searching the original full model"
  evalTactic (← `(tactic| blaster))

end Formal.Universal.Properties.UP012
