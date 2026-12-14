import Formal.Universal.Properties.UP015.Tests.OrderCounterexamples
import Formal.Universal.TxModels.Definitions.TxM016

namespace Formal.Universal.Properties.UP015.Tests.OutputParametric

open CardanoLedgerApi.IsData.Class (toTerm)
open CardanoLedgerApi.V3 (ScriptContext TxOut validScriptContext)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (State runSteps initialState applyParams cekExecuteProgram)
open PlutusCore.ByteString (ByteString)
open TxModels.OrderActions (Action spend orderWitness outputOrderAllowed)
open Support (runFor ledgerFuel)
open Support.Continuations (withOutputs)
open OrderCounterexamples (frozenTarget)

/-- The original frozen inputs are preserved exactly. Reversal stays in the
    family, independently of model validity and validator acceptance. -/
theorem frozenInputs (hash : ByteString) (outs : List TxOut) :
    spend hash .vault outs = TxModels.TxM015.spend hash outs ∧
    spend hash .cancel outs = withOutputs (TxModels.TxM016.spend hash
      (TxModels.TxM016.candidates[2]'(by decide))) outs ∧
    spend hash .update outs = withOutputs (TxModels.TxM016.spend hash
      (TxModels.TxM016.candidates[5]'(by decide))) outs ∧
    spend hash .ratify outs = withOutputs (TxModels.TxM016.spend hash
      (TxModels.TxM016.candidates[6]'(by decide))) outs :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem reversed (hash : ByteString) (a : Action) (outs : List TxOut) :
    reversal.apply (spend hash a outs) = spend hash a outs.reverse := by cases a <;> rfl

inductive Case where
  | vault | referenceCancel | exampleCancel | update | ratify

def Case.action : Case → Action
  | .vault => .vault
  | .referenceCancel | .exampleCancel => .cancel
  | .update => .update
  | .ratify => .ratify

local elab "ownerSpend%" : term => frozenTarget TxModels.TxM015.compiledCode
local elab "referenceCancel%" : term => frozenTarget TxModels.Artifacts.LinearVesting.referenceCompiledCode
local elab "exampleCancel%" : term => frozenTarget TxModels.Artifacts.LinearVesting.aiken1121CompiledCode
local elab "committeeSpend%" : term => frozenTarget TxModels.TxM014.compiledCode

def Case.target : Case → Program × ByteString
  | .vault => ownerSpend%
  | .referenceCancel => referenceCancel%
  | .exampleCancel => exampleCancel%
  | .update | .ratify => committeeSpend%

private def start (c : Case) (ctx : ScriptContext) :=
  let .Program _ body := c.target.1
  initialState (applyParams body [toTerm ctx])

private def accepts (c : Case) (ctx : ScriptContext) :=
  cekExecuteProgram c.target.1 [toTerm ctx] ledgerFuel = .Halt (.VCon .Unit)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
/-- The bound covers every output list, including arbitrarily long lists. -/
theorem terminal (c : Case) (hash : ByteString) (outs : List TxOut) :
    runFor (start c (spend hash c.action outs)) 2000 = some (.Halt (.VCon .Unit)) := by
  cases c <;> rfl

private theorem extendUnit {s : State} (n extra : Nat)
    (h : runFor s n = some (.Halt (.VCon .Unit))) :
    runSteps default s (n + extra) = .Halt (.VCon .Unit) := by
  induction n generalizing s with
  | zero => cases s <;> simp_all [runFor] <;> cases extra <;> simp_all [runSteps]
  | succ n ih => cases s <;> simp_all [Nat.succ_add, runFor, runSteps]

private theorem accepted (c : Case) (hash : ByteString) (outs : List TxOut) :
    accepts c (spend hash c.action outs) := by
  have unit := extendUnit 2000 998000 (terminal c hash outs)
  unfold accepts
  unfold start at unit
  cases eq : c.target.1 with
  | Program _ _ => simpa only [eq] using unit

theorem policy (c : Case) (hash : ByteString) (rejects : ScriptContext → Prop) :
    OrderPolicy.statement reversal outputOrderAllowed validScriptContext
      (accepts c) rejects (spend hash c.action) := by
  apply (OrderPolicy.allOrdersAllowed ..).2
  intro p _ _ _
  rw [reversed]
  exact accepted c hash p.reverse

private theorem changed (a : Action) : (orderWitness a).reverse ≠ orderWitness a := by
  intro same
  let headKey := fun (os : List TxOut) => os.head?.map (fun o => o.txOutAddress.addressCredential)
  have distinct : (headKey (orderWitness a).reverse == headKey (orderWitness a)) = false := by
    cases a <;> native_decide
  rw [same, beq_self_eq_true] at distinct
  contradiction

/-- The real hash, model-valid original and changed context, and a distinct
    output order witness permitted-branch applicability on each compiled pin. -/
theorem support (c : Case) :
    OrderPolicy.applicability reversal outputOrderAllowed true validScriptContext
      (accepts c) (spend c.target.2 c.action) := by
  refine ⟨orderWitness c.action, ?_, accepted c _ _, rfl, ?_, ?_, rfl⟩
  · cases c <;> native_decide
  · cases c <;> native_decide
  · have w := changed c.action
    cases c <;> exact w

end Formal.Universal.Properties.UP015.Tests.OutputParametric
