import PlutusCore.UPLC

/-!
# Returning to a CEK continuation

A successful evaluation must return a value to the stack it started with.
This lets a rejection proof handle all results of a subexpression without
assuming that it terminates, or evaluating its body.
-/

set_option autoImplicit false

namespace Formal.Settings.Agreement.Cek

open PlutusCore.Default (BuiltinSemanticsVariant)
open PlutusCore.UPLC.CekMachine PlutusCore.UPLC.CekValue PlutusCore.UPLC.Term

/-- The original stack is still a suffix, or evaluation has failed. -/
private def Pending (k : Stack) : State → Prop
  | .Eval s _ _ | .Return s _ => k <:+ s
  | .Error => True
  | .Halt _ => False

/-- A step can only pop frames above the original stack until the
machine reaches a return to that stack. -/
private def BeforeReturn (k : Stack) : State → Prop
  | .Eval s _ _ | .Return (_ :: s) _ => k <:+ s
  | _ => False

private theorem pending_lookup {k s : Stack} (h : k <:+ s) (ρ : Environment) (x : String) :
    Pending k (ifBoundOtherwiseError s ρ x) := by
  cases ρ with
  | EmptyEnvironment => exact True.intro
  | NonEmptyEnvironment ρ y v =>
    rw [ifBoundOtherwiseError]
    split
    · exact h
    · exact pending_lookup h ρ x
termination_by structural ρ

private theorem pending_folding {k s : Stack} (h : k <:+ s) (vs : List CekValue) :
    k <:+ step.folding vs s := by
  induction vs with
  | nil => exact h
  | cons v vs ih => exact ih.trans (List.suffix_cons _ _)

set_option maxHeartbeats 2000000 in
private theorem pending_step {k : Stack} {q : State} (h : BeforeReturn k q)
    (sv : BuiltinSemanticsVariant) : Pending k (step sv q) := by
  unfold step
  split <;> simp only [BeforeReturn] at h
  all_goals first
    | exact h
    | exact h.trans (List.suffix_cons _ _)
    | exact pending_lookup h _ _
    | exact True.intro
    | contradiction
    | skip
  all_goals try simp only [ifArgVOtherwiseError, ifArgQOtherwiseError, evalBuiltin]
  all_goals repeat' (first | exact h | exact True.intro | exact pending_folding h _ | split)

private theorem before_or_return {k : Stack} {q : State}
    (hp : Pending k q) (hne : q ≠ .Error) :
    BeforeReturn k q ∨ ∃ v, q = .Return k v := by
  cases q with
  | Error => exact False.elim (hne rfl)
  | Halt => exact False.elim hp
  | Eval => exact Or.inl hp
  | Return s v =>
    change k <:+ s at hp
    obtain ⟨pre, rfl⟩ := hp
    cases pre with
    | nil => exact .inr ⟨v, rfl⟩
    | cons f fs => exact .inl (List.suffix_append _ _)

private theorem pending_returns {sv : BuiltinSemanticsVariant} {k : Stack}
    {q : State} {n : Nat} {result : CekValue} (hp : Pending k q)
    (h : runSteps sv q n = .Halt result) :
    ∃ v m, m ≤ n ∧ runSteps sv (.Return k v) m = .Halt result := by
  induction n generalizing q with
  | zero => cases q <;> simp [Pending, runSteps] at hp h
  | succ n ih =>
    have hne : q ≠ .Error := by
      intro he
      subst q
      contradiction
    rcases before_or_return hp hne with hb | ⟨v, rfl⟩
    · have hs : runSteps sv (step sv q) n = .Halt result := by
        cases q <;> simp only [BeforeReturn] at hb <;> first | contradiction | exact h
      obtain ⟨v, m, hle, hr⟩ := ih (pending_step hb sv) hs
      exact ⟨v, m, Nat.le.step hle, hr⟩
    · exact ⟨v, n + 1, Nat.le_refl _, h⟩

/-- Before an evaluation can halt, it must return a value to its original stack. -/
theorem eval_returns {sv : BuiltinSemanticsVariant} {k : Stack} {ρ : Environment}
    {t : Term} {n : Nat} {result : CekValue}
    (h : runSteps sv (.Eval k ρ t) n = .Halt result) :
    ∃ v m, m ≤ n ∧ runSteps sv (.Return k v) m = .Halt result :=
  pending_returns (k := k) (by exact ⟨[], rfl⟩) h

end Formal.Settings.Agreement.Cek
