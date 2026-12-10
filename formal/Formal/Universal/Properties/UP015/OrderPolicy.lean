import Formal.Universal.Properties.UP015.OutputOrder

namespace Formal.Universal.Properties.UP015.OrderPolicy

open CardanoLedgerApi.V3 (ScriptContext TxOut)

/-- A model declares its order constraints independently of validator execution.
    Every valid accepted baseline must respect them. On a valid permutation of
    that baseline the property requires unit acceptance for an allowed ordering
    and explicit rejection for a forbidden ordering. -/
def statement {A : Type} (order : OutputOrder) (allowed : A → List TxOut → Bool)
    (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop)
    (context : A → ScriptContext) : Prop :=
  ∀ p, valid (context p) = true → accepts (context p) →
    allowed p (context p).scriptContextTxInfo.txInfoOutputs = true ∧
    (valid (order.apply (context p)) = true →
      if allowed p (order.apply (context p)).scriptContextTxInfo.txInfoOutputs then
        accepts (order.apply (context p))
      else
        rejects (order.apply (context p)))

/-- Demand a nonidentity witness for the particular branch being reported. -/
def applicability {A : Type} (order : OutputOrder) (allowed : A → List TxOut → Bool)
    (permitted : Bool) (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop)
    (context : A → ScriptContext) : Prop :=
  ∃ p, valid (context p) = true ∧ accepts (context p) ∧
    allowed p (context p).scriptContextTxInfo.txInfoOutputs = true ∧
    valid (order.apply (context p)) = true ∧
    (order.apply (context p)).scriptContextTxInfo.txInfoOutputs ≠
      (context p).scriptContextTxInfo.txInfoOutputs ∧
    allowed p (order.apply (context p)).scriptContextTxInfo.txInfoOutputs = permitted

theorem allOrdersAllowed {A : Type} (order : OutputOrder) (valid : ScriptContext → Bool)
    (accepts rejects : ScriptContext → Prop) (context : A → ScriptContext) :
    statement order (fun _ _ => true) valid accepts rejects context ↔
      statementFor order valid accepts context := by
  simp [statement, statementFor]

theorem allOrdersAllowed_applicability {A : Type} (order : OutputOrder) (valid : ScriptContext → Bool)
    (accepts : ScriptContext → Prop) (context : A → ScriptContext) :
    applicability order (fun _ _ => true) true valid accepts context ↔
      applicabilityFor order valid accepts context := by
  simp [applicability, applicabilityFor]

theorem allOrdersAllowed_noForbiddenWitness {A : Type} (order : OutputOrder)
    (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop) (context : A → ScriptContext) :
    ¬ applicability order (fun _ _ => true) false valid accepts context := by
  simp [applicability]

end Formal.Universal.Properties.UP015.OrderPolicy
