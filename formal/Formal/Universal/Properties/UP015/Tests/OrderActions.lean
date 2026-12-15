import Formal.Universal.TxModels.OutputAcceptance
import Formal.Universal.Properties.UP015.Tests.OrderCounterexamples
import Formal.Universal.TxModels.Definitions.TxM016

namespace Formal.Universal.Properties.UP015.Tests.OutputParametric

open CardanoLedgerApi.V3 (ScriptContext TxOut validScriptContext)
open PlutusCore.ByteString (ByteString)
open TxModels.OrderActions (Action spend orderWitness outputOrderAllowed)
open Support.Continuations (withOutputs)
open TxModels.OutputAcceptance (Case accepts accepted)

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
