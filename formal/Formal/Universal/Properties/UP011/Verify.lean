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

theorem vacuous (h : Unreachable program fuel ctx) :
    statement valid (accepts program fuel) (rejects program fuel) ctx :=
  fun p _ _ ha hr => False.elim (h p ha hr)

theorem excluded (h : Unreachable program fuel ctx) :
    ¬ applicability valid (accepts program fuel) (rejects program fuel) ctx :=
  fun ⟨p, _, _, ha, hr, _⟩ => h p ha hr

private def payment : Credential := .PubKeyCredential (bytes 28 9)

private def changed (c : ScriptContext) (replacement : Credential := payment) : ScriptContext :=
  changeContinuation c fun o =>
    {o with txOutAddress := {o.txOutAddress with addressCredential := replacement}}

/-- The actual difference guard and all other premises are checked together.
    The additional existence test limits only the search for a witness. -/
private abbrev guards (p : A) (replacement : Credential := payment) : Prop :=
  valid (ctx p) = true ∧
  isUnit (cekExecuteProgram program [toTerm (ctx p)] fuel) = true ∧
  errors program fuel (redirectContinuations (ctx p)) = true ∧
  (firstContinuation? (ctx p)).isSome = true ∧
  (firstContinuation? (ctx p)).any (fun o => o.txOutAddress.addressCredential == replacement) = false ∧
  valid (changed (ctx p) replacement) = true

theorem witnessed (p : A) (h : guards program fuel valid ctx p) :
    applicability valid (accepts program fuel) (rejects program fuel) ctx := by
  obtain ⟨v, a, r, _, d, m⟩ := h
  exact ⟨p, payment, v, unitSound _ a, errorSound _ _ _ r, d, m⟩

private abbrev changeAccepted (p : A) (replacement : Credential) : Prop :=
  guards program fuel valid ctx p replacement ∧
    isUnit (cekExecuteProgram program [toTerm (changed (ctx p) replacement)] fuel) = true

private theorem refutedBy (p : A) (replacement : Credential)
    (h : changeAccepted program fuel valid ctx p replacement) :
    ¬ statement valid (accepts program fuel) (rejects program fuel) ctx := by
  obtain ⟨⟨v, a, r, _, d, m⟩, b⟩ := h
  intro rule
  exact Support.acceptance_excludes_rejection program _ fuel (unitSound _ b)
    (rule p replacement v (unitSound _ a) (errorSound _ _ _ r) d m)

private theorem refuted (p : A) (h : changeAccepted program fuel valid ctx p payment) :
    ¬ statement valid (accepts program fuel) (rejects program fuel) ctx :=
  refutedBy program fuel valid ctx p payment h

/-- The shared probe tries both credential constructors. Each choice must
    satisfy every guard and reach unit on the changed context. -/
theorem refutedShared (p : A) (h : changeAccepted program fuel valid ctx p payment ∨
    changeAccepted program fuel valid ctx p (.ScriptCredential (bytes 28 9))) :
    ¬ statement valid (accepts program fuel) (rejects program fuel) ctx := by
  rcases h with key | script
  · exact refuted program fuel valid ctx p key
  · exact refutedBy program fuel valid ctx p _ script

elab "verifyUP011" : tactic => verify ``vacuous ``excluded ``refuted ``witnessed

end Formal.Universal.Properties.UP011
