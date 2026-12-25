import Formal.Universal.Support.SolverCertificate
import Formal.Universal.Properties.UP000.Definition
import Formal.Universal.Properties.SpendingSearch
import PlutusCore.UPLC

namespace Formal.Universal.Properties.UP000
open PlutusCore.UPLC.CekMachine (State cekExecuteProgram)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.Term (Program)
open Support (noRawUnit trySolverCertificate)
open CardanoLedgerApi.V3 (ScriptContext)
open TxModels.TxM023 (Leaves)

/-- The existential still ranges over all TxM-023 leaves. -/
abbrev suggestions := SpendingSearch.acceptanceCandidates

open Workflow.Preparation.Compatibility.SimpleRecord

/-- Prepare the schema once. Each byte field gets its own sample key and
    the single integer field stays symbolic. -/
def fundedLayout? (tags : List Nat) : Option (Nat × List (Option Nat) × List Nat) := do
  let layout ← unpackUpTo SpendingSearch.maxRecordFields tags
  guard (!layout.actions.isEmpty && layout.fields.count .integer == 1)
  let mut keys := 0
  let mut slots := #[]
  for kind in layout.fields do
    match kind with
    | .bytes =>
      slots := slots.push (some keys)
      keys := keys + 1
    | .integer => slots := slots.push none
    | .byteList => failure
  guard (keys ≥ 2)
  return (layout.constructorTag, slots.toList, layout.actions.take extraLimit)

private structure RecordPayment where
  total : Int
  field : Int
  tag : Int

private def funded (ctor : Nat) (slots : List (Option Nat)) (p : RecordPayment) : Leaves :=
  let seed := TxModels.TxM016.candidates[0]'(by decide)
  let fields := slots.map fun slot => match slot with
    | some i => PlutusCore.Data.Data.B (SpendingSearch.sampleKey i)
    | none => PlutusCore.Data.Data.I p.field
  ⟨{seed with
    ownAda := p.total
    datum := .Constr ctor fields
    redeemer := .Constr p.tag []
    feeInput := some (SpendingSearch.sampleKey 3, seed.fee)}, none⟩

/-- Funding the fee separately leaves the full input amount for one payment.
    The declared action restriction is local to this witness search. -/
private theorem ofFunded (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop)
    (ctx : Leaves → ScriptContext) (ctor : Nat) (slots : List (Option Nat)) (actions : List Nat)
    (h : ∃ p : RecordPayment, actions.any (fun i => p.tag == Int.ofNat i) = true ∧
      valid (ctx (funded ctor slots p)) = true ∧ accepts (ctx (funded ctor slots p))) :
    statement valid accepts ctx :=
  let ⟨p, _, hv, ha⟩ := h
  ⟨funded ctor slots p, hv, ha⟩

private structure PaymentAmounts where
  ownAda : Int
  fee : Int
  validFrom : Int
  firstAda : Int

private def PaymentAmounts.leaves (p : PaymentAmounts) : Leaves :=
  ⟨TxModels.TxM016.twoKeyPayments p.ownAda p.fee p.validFrom p.firstAda, none⟩

private def twoPaymentContext (ctx : Leaves → ScriptContext) (p : PaymentAmounts) : ScriptContext :=
  ctx p.leaves

/-- An accepted member of the two-payment subfamily witnesses the original existential. -/
private theorem ofTwoPayments (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop)
    (ctx : Leaves → ScriptContext) :
    statement valid accepts (twoPaymentContext ctx) → statement valid accepts ctx :=
  fun ⟨p, h⟩ => ⟨p.leaves, h⟩

private def isUnit : State → Bool
  | .Halt (.VCon .Unit) => true
  | _ => false

private theorem unitSound (s : State) (h : isUnit s = true) : s = .Halt (.VCon .Unit) := by
  unfold isUnit at h
  split at h <;> first | rfl | contradiction

/-- Every serialized script context is a Plutus datum. A proof of bounded
    nonacceptance on all raw data excludes every modeled acceptance witness. -/
private theorem noWitness {A : Type} (p : Program) (fuel : Nat)
    (valid : ScriptContext → Bool) (ctx : A → ScriptContext)
    (none : noRawUnit p fuel) :
    ¬ statement valid (fun c => cekExecuteProgram p [toTerm c] fuel = .Halt (.VCon .Unit)) ctx :=
  fun ⟨_, _, accepted⟩ => none _ accepted

open Lean Elab Tactic Meta in
def tryNoWitness : TacticM Bool := do
  let attempt ← `(tactic| refine (iff_false_intro
    (noWitness _ _ _ _ (by unfold noRawUnit; intro d; blaster))).2 ?_)
  trySolverCertificate attempt ``False "UP-000 auxiliary nonacceptance proof"

open Lean Elab Tactic in
private def tryPayment (attempt : TSyntax `tactic) : TacticM Bool := do
  let before ← saveState
  let solved ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
    evalTactic attempt
    unless (← getUnsolvedGoals).isEmpty && !(← getThe Core.State).messages.hasErrors do
      throwError "incomplete symbolic witness search"
  unless solved do before.restore
  return solved

open Lean Elab Tactic in
/-- Concrete and symbolic witnesses suffice for existence. If both searches
    miss, retain bounded nonacceptance and the complete original family. -/
elab "verifyUP000" tags:num* : tactic => do
  let hints := tags.toList.map (·.getNat)
  let inputs := quote hints
  for n in [:(suggestions hints).length] do
    let i := Syntax.mkNumLit (toString n)
    let attempt ← `(tactic| exact ⟨(suggestions $inputs)[$i]'(by decide),
      by native_decide, unitSound _ (by native_decide)⟩)
    let solved ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
      evalTactic attempt
      unless (← getGoals).isEmpty do throwError "incomplete witness"
    if solved then
      logInfo m!"UP-000 TxM-023 verified native witness {n}"
      return
  if let some (ctor, slots, actions) := fundedLayout? hints then
    -- Bound only this extra Z3 query. An undetermined result restores the
    -- original goal for the existing searches at the same CEK allowance.
    let attempt ← `(tactic|
      (apply ofFunded _ _ _ $(quote ctor) $(quote slots) $(quote actions)
       dsimp only [funded, List.map]
       blaster (timeout: 5)))
    if ← tryPayment attempt then
      logInfo "UP-000 TxM-023 proved existence in the symbolic funded record search"
      return
  if ← tryPayment (← `(tactic| (apply ofTwoPayments; unfold statement; blaster))) then
    logInfo "UP-000 TxM-023 proved existence in the symbolic two-payment search"
    return
  if ← tryNoWitness then
    logInfo "UP-000 TxM-023 proved no serialized input can reach unit"
  else
    logInfo "UP-000 TxM-023 searching the full model"
  evalTactic (← `(tactic| blaster))
end Formal.Universal.Properties.UP000
