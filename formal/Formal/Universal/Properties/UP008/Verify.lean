import Formal.Universal.Properties.UP008.Definition
import Formal.Universal.Properties.ContinuationCheck

namespace Formal.Universal.Properties.UP008

open ContinuationCheck
open CardanoLedgerApi.IsData.Class (toTerm)
open CardanoLedgerApi.V3 (ScriptContext TxOutRef)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open Support.Continuations
open TxModels.ContinuationGuards (Unreachable)

variable {A : Type} (program : Program) (fuel : Nat) (valid : ScriptContext → Bool)
    (ctx : A → ScriptContext)

private theorem vacuous (h : Unreachable program fuel ctx) :
    statement valid (accepts program fuel) (rejects program fuel) ctx :=
  fun p _ _ _ ha hr => False.elim (h p ha hr)

private theorem excluded (h : Unreachable program fuel ctx) :
    ¬ applicability valid (accepts program fuel) (rejects program fuel) ctx :=
  fun ⟨p, _, _, _, ha, hr, _⟩ => h p ha hr

private def fundingRef : TxOutRef := ⟨bytes 32 99, 0⟩

private def changed (c : ScriptContext) : ScriptContext :=
  addJunkFrom c fundingRef 2000000

/-- The candidate uses a fresh input. The quantified statement still permits
    every input reference and amount meeting the four original guards. -/
private abbrev guards (p : A) : Prop :=
  valid (ctx p) = true ∧
  isUnit (cekExecuteProgram program [toTerm (ctx p)] fuel) = true ∧
  errors program fuel (redirectContinuations (ctx p)) = true ∧
  (firstContinuation? (ctx p)).isSome = true ∧
  valid (changed (ctx p)) = true

private theorem witnessed (p : A) (h : guards program fuel valid ctx p) :
    applicability valid (accepts program fuel) (rejects program fuel) ctx := by
  obtain ⟨v, a, r, _, m⟩ := h
  exact ⟨p, fundingRef, 2000000, v, unitSound _ a, errorSound _ _ _ r, m⟩

private theorem refuted (p : A) (h : guards program fuel valid ctx p ∧
    isUnit (cekExecuteProgram program [toTerm (changed (ctx p))] fuel) = true) :
    ¬ statement valid (accepts program fuel) (rejects program fuel) ctx := by
  obtain ⟨⟨v, a, r, _, m⟩, b⟩ := h
  intro rule
  exact Support.acceptance_excludes_rejection program _ fuel (unitSound _ b)
    (rule p fundingRef 2000000 v (unitSound _ a) (errorSound _ _ _ r) m)

elab "verifyUP008" : tactic => verify ``vacuous ``excluded ``refuted ``witnessed

end Formal.Universal.Properties.UP008
