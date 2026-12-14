import Formal.Universal.Support.Execution

namespace Formal.Universal.Properties.UP013.Tests.VestingRange.Composition

open PlutusCore.UPLC.CekMachine (State step runSteps cekExecuteProgram initialState applyParams)
open PlutusCore.UPLC.Term (Term Program)
open Formal.Universal.Support (runFor rejectedWithin)

abbrev unitHalt : State := .Halt (.VCon .Unit)

/-- Compare the actual original acceptance and changed explicit error at the same fuel. -/
def Dominates (original changed : State) : Prop :=
  ∀ fuel, runSteps default original fuel = unitHalt → runFor changed fuel = some .Error

def Running : State → Prop
  | .Eval .. | .Return .. => True
  | _ => False

theorem accepted_runFor {s : State} {fuel : Nat} (h : runSteps default s fuel = unitHalt) :
    runFor s fuel = some unitHalt := by
  induction fuel generalizing s with
  | zero => cases s <;> simp_all [runSteps, runFor, unitHalt]
  | succ n ih => cases s <;> simp_all [runSteps, runFor, unitHalt]

theorem terminal_more {s out : State} {n : Nat} (h : runFor s n = some out) (extra : Nat) :
    runFor s (n + extra) = some out := by
  induction n generalizing s with
  | zero => cases s <;> simp_all [runFor] <;> subst out <;> cases extra <;> rfl
  | succ n ih =>
    cases s <;> simp_all [Nat.succ_add, runFor] <;> subst out <;> rfl

theorem terminal_mono {s out : State} {n m : Nat} (h : runFor s n = some out) (le : n ≤ m) :
    runFor s m = some out := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
  exact terminal_more h extra

/-- At a divergent branch a lower bound on original acceptance supplies the fuel for
    the explicit error on the changed branch. Includes immediate and slower rejections. -/
theorem cutpoint {a b : State} {cost : Nat}
    (early : ∀ fuel < cost, runSteps default a fuel ≠ unitHalt)
    (err : runFor b cost = some .Error) : Dominates a b := by
  intro fuel accepted
  by_cases h : fuel < cost
  · exact False.elim (early fuel h accepted)
  · exact terminal_mono err (Nat.le_of_not_gt h)

/-- Each transition counted in the prefix starts in an active CEK state. -/
inductive Prefix : Nat → State → State → Prop where
  | empty (s) : Prefix 0 s s
  | next {n s t} : Running s → Prefix n (step default s) t → Prefix (n + 1) s t

theorem one_step {a b : State} (ra : Running a) (rb : Running b)
    (rest : Dominates (step default a) (step default b)) : Dominates a b := by
  intro fuel
  cases fuel with
  | zero => cases a <;> simp_all [Running, runSteps, unitHalt]
  | succ n =>
    have h := rest n
    cases a <;> cases b <;> simp_all [Running, runSteps, runFor]

/-- Separate path certificates can be combined when their measured lengths match. -/
theorem paired_prefix {n : Nat} {a b a' b' : State}
    (original : Prefix n a a') (changed : Prefix n b b') (suffix : Dominates a' b') :
    Dominates a b := by
  induction original generalizing b with
  | empty _ => cases changed; exact suffix
  | next ra _ ih =>
    cases changed with
    | next rb rem =>
      exact one_step ra rb (ih rem suffix)

/-- Transfer the state comparison to explicit rejection of the changed program
    application at the same fuel as original acceptance. -/
theorem program_rejection (p : Program) (original changed : List Term) (fuel : Nat)
    (proof : match p with
      | .Program _ body => Dominates (initialState (applyParams body original))
        (initialState (applyParams body changed)))
    (accepted : cekExecuteProgram p original fuel = unitHalt) :
    rejectedWithin p changed fuel := by
  cases p with
  | Program ver body =>
    have out := proof fuel accepted
    simp [rejectedWithin, out]

end Formal.Universal.Properties.UP013.Tests.VestingRange.Composition
