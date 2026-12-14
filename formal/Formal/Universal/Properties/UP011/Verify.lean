import Formal.Universal.Properties.UP011.Definition
import Formal.Universal.Properties.ContinuationCheck

namespace Formal.Universal.Properties.UP011

open ContinuationCheck
open CardanoLedgerApi.IsData.Class (toTerm)
open CardanoLedgerApi.V3 (ScriptContext Credential)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open TxModels.ContinuationGuards (Unreachable)

variable {A : Type} (program : Program) (fuel : Nat) (valid : ScriptContext → Bool)
    (ctx : A → ScriptContext)

private theorem vacuous (h : Unreachable program fuel ctx) :
    statement valid (accepts program fuel) (rejects program fuel) ctx :=
  fun p _ _ ha hr => False.elim (h p ha hr)

private theorem excluded (h : Unreachable program fuel ctx) :
    ¬ applicability valid (accepts program fuel) (rejects program fuel) ctx :=
  fun ⟨p, _, _, ha, hr, _⟩ => h p ha hr

private def payment : Credential := .PubKeyCredential (bytes 28 9)

private def changed (c : ScriptContext) : ScriptContext :=
  changeContinuation c fun o =>
    {o with txOutAddress := {o.txOutAddress with addressCredential := payment}}

/-- The actual difference guard and all other premises are checked together.
    The additional existence test limits only the search for a witness. -/
private abbrev guards (p : A) : Prop :=
  valid (ctx p) = true ∧
  isUnit (cekExecuteProgram program [toTerm (ctx p)] fuel) = true ∧
  errors program fuel (redirectContinuations (ctx p)) = true ∧
  (firstContinuation? (ctx p)).isSome = true ∧
  (firstContinuation? (ctx p)).any (fun o => o.txOutAddress.addressCredential == payment) = false ∧
  valid (changed (ctx p)) = true

private theorem witnessed (p : A) (h : guards program fuel valid ctx p) :
    applicability valid (accepts program fuel) (rejects program fuel) ctx := by
  obtain ⟨v, a, r, _, d, m⟩ := h
  exact ⟨p, payment, v, unitSound _ a, errorSound _ _ _ r, d, m⟩

private theorem refuted (p : A) (h : guards program fuel valid ctx p ∧
    isUnit (cekExecuteProgram program [toTerm (changed (ctx p))] fuel) = true) :
    ¬ statement valid (accepts program fuel) (rejects program fuel) ctx := by
  obtain ⟨⟨v, a, r, _, d, m⟩, b⟩ := h
  intro rule
  exact Support.acceptance_excludes_rejection program _ fuel (unitSound _ b)
    (rule p payment v (unitSound _ a) (errorSound _ _ _ r) d m)

elab "verifyUP011" : tactic => verify ``vacuous ``excluded ``refuted ``witnessed

end Formal.Universal.Properties.UP011
