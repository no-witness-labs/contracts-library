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

open Lean Elab Tactic in
elab "verifyTimedRange" tags:num* : tactic => do
  let hints := tags.toList.map (·.getNat)
  let inputs := quote hints
  checkRange true (SpendingSearch.acceptanceCandidates hints).length (fun n => do
    let i := Syntax.mkNumLit (toString n)
    `(term| (SpendingSearch.acceptanceCandidates $inputs)[$i]'(by decide))) tryReplacementError

end Formal.Universal.Properties.UP013
