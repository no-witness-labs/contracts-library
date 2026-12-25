import Formal.Universal.Properties.SpendingSearch
import Formal.Universal.Properties.UP013.WitnessSearch
import Formal.Universal.Properties.FirstOutput

set_option autoImplicit false

namespace Formal.Universal.Properties.UP013

open FirstOutput (errorAt rejectedAt)
open CardanoLedgerApi.V3 (ScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.Data (Data)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open Support (rejectedWithin trySolverCertificate)

/-- The eighth TxInfo field is the exact two-bound replacement. Every
    other field, including the redeemer and script purpose, stays arbitrary. -/
private def changedInput (a b c d e f g red purpose : Data) (rest : List Data) : Data :=
  .Constr 0 [.Constr 0 (a :: b :: c :: d :: e :: f :: g :: rangeAlways :: rest), red, purpose]

private def replacementError (p : Program) (n : Nat) : Prop :=
  ∀ (a b c d e f g red purpose : Data) (rest : List Data),
    errorAt p n (changedInput a b c d e f g red purpose rest)

/-- A stronger serialized rejection suffices for every context in the full
    family. This implication alone cannot establish applicability. -/
private theorem rejectsAlways {A : Type} (p : Program) (n fuel : Nat)
    (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop)
    (ctx : A → ScriptContext) (enough : n ≤ fuel) (cert : replacementError p n) :
    statement valid accepts (fun c => rejectedWithin p [toTerm c] fuel) ctx := by
  intro q _ _ _
  exact rejectedAt (cert _ _ _ _ _ _ _ _ _ _) enough

open Lean Elab Tactic in
private def tryReplacementError : TacticM Bool := do
  let program := mkIdent ((← getCurrNamespace) ++ `program)
  let proof ← `(tactic| refine (iff_true_intro
    (rejectsAlways $program 1024 Support.ledgerFuel _ _ _ (by decide) (by
       unfold replacementError
       intro a b c d e f g red purpose rest
       blaster))).2 ?_)
  trySolverCertificate proof ``True "UP-013 uniform error on the fully unbounded range"

open SpendingSearch (funded fundedLayout? RecordPayment)
open TxModels.TxM023 (Leaves)

/-- Each job checks all three premises on one proposed transaction.
    A success here gives no universal conclusion. -/
private def eligible (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop)
    (actions : List Nat) (p : RecordPayment) (c : ScriptContext) : Prop :=
  actions.any (fun i => p.tag == Int.ofNat i) = true ∧ valid c = true ∧
    accepts c ∧ valid (withRange c rangeAlways) = true

private theorem recordApplies (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop)
    (ctx : Leaves → ScriptContext) (ctor : Nat) (slots : List (Option Nat)) (actions : List Nat)
    (h : ∃ p, eligible valid accepts actions p (ctx (funded ctor slots p))) :
    applicability valid accepts ctx := by
  obtain ⟨p, _, hv, ha, hm⟩ := h
  exact premises_apply _ _ _ (funded ctor slots p) hv ha hm

private theorem recordRefutes (prog : Program) (fuel : Nat) (valid : ScriptContext → Bool)
    (ctx : Leaves → ScriptContext) (ctor : Nat) (slots : List (Option Nat)) (actions : List Nat)
    (h : ∃ p, let c := ctx (funded ctor slots p)
      let accepts := fun t : ScriptContext =>
        cekExecuteProgram prog [toTerm t] fuel = .Halt (.VCon .Unit)
      eligible valid accepts actions p c ∧ accepts (withRange c rangeAlways)) :
    ¬ statement valid
      (fun c => cekExecuteProgram prog [toTerm c] fuel = .Halt (.VCon .Unit))
      (fun c => rejectedWithin prog [toTerm c] fuel) ctx := by
  obtain ⟨p, ⟨_, hv, ha, hm⟩, hb⟩ := h
  exact acceptedUnbounded_refutes _ _ _ _ (funded ctor slots p) hv ha hm hb

open Lean Elab Tactic in
private def tryFunded (hints : List Nat) (isMain : Bool) : TacticM Bool := do
  let some (ctor, slots, actions) := fundedLayout? hints | return false
  let spend := mkIdent ((← getCurrNamespace) ++ `spend)
  let solve ← `(tactic|
    (dsimp only [eligible, funded, List.map, $spend:term, TxModels.TxM024.spend]
     blaster (timeout: 5)))
  let attempt ← if isMain then
    `(tactic| refine (iff_false_intro
      (recordRefutes _ _ _ _ $(quote ctor) $(quote slots) $(quote actions) (by $solve:tactic))).2 ?_)
  else
    `(tactic| refine (iff_true_intro
      (recordApplies _ _ _ $(quote ctor) $(quote slots) $(quote actions) (by $solve:tactic))).2 ?_)
  let label := if isMain then "accepted range replacement" else "applicability"
  trySolverCertificate attempt (if isMain then ``False else ``True) s!"UP-013 funded record {label}"

open Lean Elab Tactic in
elab "verifyTimedRange" tags:num* : tactic => do
  let hints := tags.toList.map (·.getNat)
  let inputs := quote hints
  checkRange true (SpendingSearch.acceptanceCandidates hints).length (fun n => do
    let i := Syntax.mkNumLit (toString n)
    `(term| (SpendingSearch.acceptanceCandidates $inputs)[$i]'(by decide)))
    tryReplacementError (tryFunded hints)

end Formal.Universal.Properties.UP013
