import Blaster
import Formal.Universal.Properties.UP001.Definition
import Formal.Universal.TxModels.Definitions.TxM017

namespace Formal.Universal.Properties.UP001

open CardanoLedgerApi.V3 (Credential ScriptContext TxInfo)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.Data (Data)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (State step runSteps cekExecuteProgram initialState applyParams)
open Formal.Universal.Support (runFor)
open Formal.Universal.Workflow (Purpose)
open Formal.Universal.TxModels.TxM017 (Payload ctx)

/-- Reaching a terminal state early gives the same result under every fuel extension. -/
private theorem extendTerminal {s terminal : State} (n extra : Nat)
    (h : runFor s n = some terminal) : runSteps default s (n + extra) = terminal := by
  induction n generalizing s with
  | zero => cases s <;> simp_all [runFor] <;> subst terminal <;> cases extra <;> rfl
  | succ n ih =>
    cases s <;> simp_all [Nat.succ_add, runFor, runSteps] <;> subst terminal <;> rfl

private def start (p : Program) (c : ScriptContext) : State :=
  let .Program _ body := p
  initialState (applyParams body [toTerm c])

private theorem reached (p : Program) (c : ScriptContext) (fuel short : Nat) (terminal : State)
    (enough : short ≤ fuel) (h : runFor (start p c) short = some terminal) :
    cekExecuteProgram p [toTerm c] fuel = terminal := by
  have eq : short + (fuel - short) = fuel := by omega
  cases p with
  | Program version body =>
    change runSteps default _ fuel = terminal
    rw [← eq]
    exact extendTerminal short (fuel - short) h

private def accepts (p : Program) (fuel : Nat) (c : ScriptContext) : Prop :=
  cekExecuteProgram p [toTerm c] fuel = .Halt (.VCon .Unit)

private theorem uniformError {A : Type} (p : Program) (fuel short : Nat)
    (context : A → Data → ScriptContext) (enough : short ≤ fuel)
    (errors : ∀ r t, runFor (start p (context t r)) short = some .Error) :
    statement (accepts p fuel) context := by
  intro r t accepted
  unfold accepts at accepted
  rw [reached p (context t r) fuel short _ enough (errors r t)] at accepted
  contradiction

/-- UP-001 has no ledger-validity premise, so any accepted model input is a counterexample. -/
private def sample (datum : Option Data) (purpose : Purpose) : TxInfo × Payload purpose :=
  let tx : TxInfo := ⟨[], [], [], 0, [], [], [], .I 0, [], [], [], "", [], [], .I 0, .I 0⟩
  let cred : Credential := .PubKeyCredential ""
  match purpose with
  | .spend => (tx, ⟨"", 0⟩, datum)
  | .mint => (tx, ("" : PlutusCore.ByteString.ByteString))
  | .withdraw => (tx, cred)
  | .publish => (tx, 0, .TxCertRegStaking cred none)
  | .vote => (tx, .StakePoolVoter "")
  | .propose => (tx, 0, ⟨0, cred, .I 0⟩)

private theorem acceptedSample (p : Program) (fuel short : Nat) (purpose : Purpose)
    (datum : Option Data) (enough : short ≤ fuel)
    (halt : runFor (start p (ctx purpose (sample datum purpose) (.I 0))) short =
      some (.Halt (.VCon .Unit))) : ¬ statement (accepts p fuel) (ctx purpose) :=
  fun h => h (.I 0) (sample datum purpose) (reached p _ fuel short _ enough halt)

open Lean Elab Tactic Meta in
/-- A certificate leaves only a logically equivalent True or False for the scoped
    solver observation. Failed certificates restore the original open-purpose goal. -/
elab "verifyUP001" : tactic => do
  let check := fun (attempt : Syntax) (expected : Name) => do
    let before ← saveState
    let success ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
      evalTactic attempt
      let [residual] ← getUnsolvedGoals | throwError "incomplete purpose certificate"
      unless ← isDefEq (← residual.getType) (mkConst expected) do
        throwError "unexpected purpose certificate residual"
    if !success then before.restore
    return success
  let uniform ← `(tactic| refine (iff_true_intro (uniformError _ _ 512 _ (by decide)
    (by intro r t; set_option maxRecDepth 8192 in rfl))).2 ?_)
  if ← check uniform ``True then
    logInfo "UP-001 verified uniform CEK error within 512 steps"
  else
    let samples ← #[← `(none), ← `(some (.I 0))].mapM fun datum =>
      `(tactic| refine (iff_false_intro (acceptedSample _ _ 512 _ $datum (by decide)
        (by set_option maxRecDepth 8192 in rfl))).2 ?_)
    for attempt in samples do
      if ← check attempt ``False then
        logInfo "UP-001 verified unit-returning counterexample within 512 steps"
        break
  evalTactic (← `(tactic| blaster))

end Formal.Universal.Properties.UP001
