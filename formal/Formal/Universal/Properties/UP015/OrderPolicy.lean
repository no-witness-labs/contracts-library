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

/-- Every accepted model-valid original must obey the independently declared order policy. -/
def baseline {A : Type} (allowed : A → List TxOut → Bool) (valid : ScriptContext → Bool)
    (accepts : ScriptContext → Prop) (context : A → ScriptContext) : Prop :=
  ∀ p, valid (context p) = true → accepts (context p) →
    allowed p (context p).scriptContextTxInfo.txInfoOutputs = true

/-- An accepted valid original can witness baseline reachability even if it violates the policy. -/
def baselineWitness {A : Type} (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop)
    (context : A → ScriptContext) : Prop :=
  ∃ p, valid (context p) = true ∧ accepts (context p)

def reorderBranch {A : Type} (order : OutputOrder) (allowed : A → List TxOut → Bool)
    (permitted : Bool) (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop)
    (context : A → ScriptContext) : Prop :=
  ∀ p, valid (context p) = true → accepts (context p) →
    allowed p (context p).scriptContextTxInfo.txInfoOutputs = true →
    valid (order.apply (context p)) = true →
    allowed p (order.apply (context p)).scriptContextTxInfo.txInfoOutputs = permitted →
    if permitted then accepts (order.apply (context p)) else rejects (order.apply (context p))

/-- The three reported components cover the full policy statement. -/
theorem splitEquivalent {A : Type} (order : OutputOrder) (allowed : A → List TxOut → Bool)
    (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop) (context : A → ScriptContext) :
    statement order allowed valid accepts rejects context ↔
      baseline allowed valid accepts context ∧
      reorderBranch order allowed true valid accepts rejects context ∧
      reorderBranch order allowed false valid accepts rejects context := by
  constructor
  · intro h
    refine ⟨fun p hv ha => (h p hv ha).1, ?_, ?_⟩
    all_goals
      intro p hv ha _ hc hb
      simpa [hb] using (h p hv ha).2 hc
  · rintro ⟨base, yes, no⟩ p hv ha
    have hb := base p hv ha
    refine ⟨hb, fun hc => ?_⟩
    cases h : allowed p (order.apply (context p)).scriptContextTxInfo.txInfoOutputs with
    | false => exact no p hv ha hb hc h
    | true => exact yes p hv ha hb hc h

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

private def existsWithCandidate {A : Type} (candidate : A) (predicate : A → Prop) : Prop :=
  predicate candidate ∨ ∃ p, predicate p

private theorem existsWithCandidate_iff {A : Type} (candidate : A) (predicate : A → Prop) :
    existsWithCandidate candidate predicate ↔ ∃ p, predicate p :=
  ⟨fun h => h.elim (fun hp => ⟨candidate, hp⟩) id, Or.inr⟩

/-- Try the supplied baseline first, with the original existence claim as a fallback. -/
def baselineWitnessWithCandidate {A : Type} (candidate : A) (valid : ScriptContext → Bool)
    (accepts : ScriptContext → Prop) (context : A → ScriptContext) : Prop :=
  existsWithCandidate candidate fun p => valid (context p) = true ∧ accepts (context p)

theorem baselineWitnessWithCandidate_iff {A : Type} (candidate : A) (valid : ScriptContext → Bool)
    (accepts : ScriptContext → Prop) (context : A → ScriptContext) :
    baselineWitnessWithCandidate candidate valid accepts context ↔ baselineWitness valid accepts context :=
  existsWithCandidate_iff _ _

/-- Evaluate all applicability guards on a concrete candidate before searching the full family. -/
def applicabilityWithCandidate {A : Type} (candidate : A) (order : OutputOrder)
    (allowed : A → List TxOut → Bool) (permitted : Bool) (valid : ScriptContext → Bool)
    (accepts : ScriptContext → Prop) (context : A → ScriptContext) : Prop :=
  existsWithCandidate candidate fun p => valid (context p) = true ∧ accepts (context p) ∧
    allowed p (context p).scriptContextTxInfo.txInfoOutputs = true ∧
    valid (order.apply (context p)) = true ∧
    (order.apply (context p)).scriptContextTxInfo.txInfoOutputs ≠
      (context p).scriptContextTxInfo.txInfoOutputs ∧
    allowed p (order.apply (context p)).scriptContextTxInfo.txInfoOutputs = permitted

theorem applicabilityWithCandidate_iff {A : Type} (candidate : A) (order : OutputOrder)
    (allowed : A → List TxOut → Bool) (permitted : Bool) (valid : ScriptContext → Bool)
    (accepts : ScriptContext → Prop) (context : A → ScriptContext) :
    applicabilityWithCandidate candidate order allowed permitted valid accepts context ↔
      applicability order allowed permitted valid accepts context :=
  existsWithCandidate_iff _ _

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
