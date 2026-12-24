import Formal.Common
import Formal.Settings.Agreement.Cek
import Formal.Settings.Script
import Formal.Settings.Spec

/-!
# SET-020: Apply deadline decoding

For the pinned spend program, a successful Apply must read an integer from
the deadline option. We reason about the CEK transitions directly. An
unrelated guard may return any value, provided neither branch can succeed
with a malformed deadline. No bound on transaction size is needed.
-/

set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 1500000

namespace Formal.Settings.Agreement.Deadline

open PlutusCore.Data (Data)
open PlutusCore.UPLC.CekMachine
open PlutusCore.UPLC.CekValue
open PlutusCore.UPLC.Term
open PlutusCore.UPLC.Builtins
open CardanoLedgerApi.V3 (ScriptContext TxOutRef)
open Formal.Common (validatorRejects)
open Formal.Settings.Spec
open Formal.Settings.Script (spendValidator)

/-- Failure to accept for every fuel amount also implies rejection at the
catalogue's five-million-step limit. -/
private def Rejects (s : State) : Prop :=
  ∀ fuel, runSteps default s fuel ≠ .Halt (.VCon .Unit)

private theorem eval_step {k : Stack} {ρ : Environment} {t : Term}
    (h : Rejects (step default (.Eval k ρ t))) : Rejects (.Eval k ρ t) := by
  intro n
  cases n with
  | zero => simp [runSteps]
  | succ n => exact h n

private theorem return_step {k : Stack} {v : CekValue}
    (h : Rejects (step default (.Return k v))) : Rejects (.Return k v) := by
  intro n
  cases n with
  | zero => simp [runSteps]
  | succ n => exact h n

private theorem error_rejects : Rejects .Error := by
  intro n
  cases n <;> simp [runSteps]

private theorem rejects_program {ctx : ScriptContext} {p : Program}
    (h : Rejects (initialState (applyParams (match p with | .Program _ body => body)
      [CardanoLedgerApi.IsData.Class.toTerm ctx]))) :
    validatorRejects ctx p := by
  cases p
  exact h 5000000

/-- Every possible return value leads to rejection. If evaluation instead
errors or exhausts its fuel, it cannot return unit either. -/
private theorem skip_eval {k : Stack} {ρ : Environment} {t : Term}
    (h : ∀ v, Rejects (.Return k v)) : Rejects (.Eval k ρ t) := by
  intro n hn
  obtain ⟨v, m, _, hv⟩ := Cek.eval_returns hn
  exact h v m hv

/-- Abstract the argument to a lambda by proving its body rejects every value. -/
private theorem skip_let {x : String} {k : Stack} {ρ env : Environment} {body arg : Term}
    (h : ∀ v, Rejects (.Eval k (.NonEmptyEnvironment ρ x v) body)) :
    Rejects (.Eval (.RightApplicationOfValue (.VLam x body ρ) :: k) env arg) := by
  apply skip_eval
  intro v
  exact return_step (h v)

private abbrev branchBuiltin : CekValue :=
  .VBuiltin .IfThenElse [] (.More .ArgV (.More .ArgV (.One .ArgV)))

/-- For an internal conditional, prove both continuations reject. The
lookup premise checks the actual builtin. A non-boolean guard errors. -/
private theorem skip_guard {frame : Frame} {tail : Stack} {ρ env : Environment}
    {g yes no : Term} {x : String}
    (lookup : ∀ s, ifBoundOtherwiseError s ρ x = .Return s branchBuiltin)
    (hy : Rejects (.Eval (frame :: tail) ρ yes)) (hn : Rejects (.Eval (frame :: tail) ρ no)) :
    Rejects (.Eval (.ConstructorArgument 0 [] [.Delay yes, .Delay no] ρ ::
      .CaseScrutinee [.Var x] ρ :: .ForceFrame :: frame :: tail) env g) := by
  apply skip_eval
  intro v
  repeat first | apply eval_step | apply return_step
  change Rejects (ifBoundOtherwiseError
    (step.folding [.VDelay no ρ, .VDelay yes ρ, v].reverse (.ForceFrame :: frame :: tail)) ρ x)
  rw [lookup]
  repeat first | apply eval_step | apply return_step
  cases v with
  | VCon c =>
    cases c with
    | Bool b =>
      cases b
      · apply return_step
        exact hn
      · apply return_step
        exact hy
    | _ => exact error_rejects
  | _ => exact error_rejects

/-- Taking the head of the option payload and reading it as an integer
cannot succeed for an empty list or a non-integer head. -/
private theorem deadline_head {k : Stack} {ys : List Data}
    (hbad : ∀ (t : Int) (ts : List Data), ys ≠ .I t :: ts) :
    Rejects (step default (.Return
      (.RightApplicationOfValue (.VBuiltin .HeadList [] (.One .ArgV)) ::
       .RightApplicationOfValue (.VBuiltin .UnIData [] (.One .ArgV)) :: k)
      (.VCon (.ConstDataList ys)))) := by
  cases ys with
  | nil => exact error_rejects
  | cons y ts =>
    cases y with
    | I i => exact False.elim (hbad i ts rfl)
    | _ =>
      apply return_step
      exact error_rejects

/-- An empty or non-integer deadline payload rejects. All tags and list
tails left as variables are arbitrary. -/
theorem reject_bad_deadline {ctx : ScriptContext} {ref : TxOutRef}
    {tag outIx : Int} {c x : Data} {xs ys rest : List Data}
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref
      (some (.Constr tag (c :: .Constr 0 (x :: xs) :: .Constr 0 ys :: rest))))
    (hr : ctx.scriptContextRedeemer = spendRedeemerData (.apply outIx))
    (hbad : ∀ (t : Int) (ts : List Data), ys ≠ .I t :: ts) :
    validatorRejects ctx spendValidator := by
  rcases ctx with ⟨info, rd, si⟩
  change si = _ at hsi
  change rd = _ at hr
  subst si rd
  apply rejects_program
  -- Batch the deterministic prefix to keep Lean's tactic stack small.
  -- The batch size is independent of the validator's execution budget.
  iterate 10
    iterate 40
      first | apply eval_step | apply return_step
  -- In the pinned program dbi_46 binds the lower validity bound. The
  -- proof allows any result of that lookup, including any CEK value.
  repeat first | apply skip_let (x := "dbi_46") | apply eval_step | apply return_step
  intro lower
  -- The conditional rule requires a nonempty outer stack. It cannot
  -- skip the final condition that decides whether to return unit.
  repeat' first
    | apply error_rejects
    | (apply skip_guard; intro; rfl)
    | apply eval_step
    | apply return_step
  exact deadline_head hbad

end Formal.Settings.Agreement.Deadline
