import Formal.Universal.Properties.UP015.OrderPolicy
import Formal.Universal.TxModels.Definitions.TxM007
import Formal.Universal.TxModels.Definitions.TxM012
import Formal.Universal.TxModels.Definitions.TxM013
import Formal.Universal.TxModels.Definitions.TxM014
import Formal.Universal.TxModels.Definitions.TxM015
import Formal.Universal.TxModels.Definitions.TxM019

namespace Formal.Universal.Properties.UP015.Tests.OrderFamilies

open CardanoLedgerApi.V3 (ScriptContext TxOut)
open PlutusCore.ByteString (ByteString)
open Formal.Universal.Workflow (TargetDescription)
open Formal.Universal.TxModels
open TxM019 (Action Leaves)

/-- The five historical constructors and the three new output-parametric families.
    Each action retains its original input type, including Claim's symbolic script hash. -/
def specialised (hash : ByteString) : (a : Action) → Leaves a → ScriptContext
  | .spend => TxM015.spend hash
  | .claim => TxM007.claim
  | .cancel => OrderActions.spend hash .cancel
  | .indexed => TxM012.indexed hash
  | .unordered => TxM013.unordered hash
  | .update => OrderActions.spend hash .update
  | .ratify => OrderActions.spend hash .ratify
  | .rotate => TxM014.rotate hash

def policy : (a : Action) → Leaves a → List TxOut → Bool
  | .spend => TxM015.outputOrderAllowed
  | .claim => TxM007.outputOrderAllowed
  | .indexed => TxM012.outputOrderAllowed
  | .unordered => TxM013.outputOrderAllowed
  | .rotate => TxM014.outputOrderAllowed
  | .cancel | .update | .ratify => OrderActions.outputOrderAllowed

/-- Equality of the builders preserves the entire transaction in either direction.
    Policy equality holds for every output list, including the reversed one. -/
theorem familyExact (hash : ByteString) (a : Action) :
    TxM019.context hash a = specialised hash a ∧ TxM019.outputOrderAllowed a = policy a := by
  cases a <;> exact ⟨rfl, rfl⟩

structure Input (target : TargetDescription) where
  action : Action
  leaves : Leaves action
  enabled : action ∈ TxM019.actions target

def context {target} (hash : ByteString) (p : Input target) :=
  TxM019.context hash p.action p.leaves

def allowed {target} (p : Input target) :=
  TxM019.outputOrderAllowed p.action p.leaves

variable (target : TargetDescription) (hash : ByteString) (order : OutputOrder)
    (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop)

/-- The full policy over the admitted union is exactly the conjunction of the
    specialised statements, for arbitrary validity and execution predicates. -/
theorem propertyExact :
    OrderPolicy.statement order allowed valid accepts rejects (context (target := target) hash) ↔
      ∀ a ∈ TxM019.actions target,
        OrderPolicy.statement order (policy a) valid accepts rejects (specialised hash a) := by
  constructor
  · intro h a enabled
    rw [← (familyExact hash a).1, ← (familyExact hash a).2]
    exact fun p => h ⟨a, p, enabled⟩
  · rintro all ⟨a, p, enabled⟩
    have h := all a enabled
    rw [← (familyExact hash a).1, ← (familyExact hash a).2] at h
    exact h p

/-- Precisely the three registered implications for every enabled action. -/
theorem componentsExact :
    OrderPolicy.statement order allowed valid accepts rejects (context (target := target) hash) ↔
      ∀ a ∈ TxM019.actions target,
        OrderPolicy.baseline (policy a) valid accepts (specialised hash a) ∧
        OrderPolicy.reorderBranch order (policy a) true valid accepts rejects (specialised hash a) ∧
        OrderPolicy.reorderBranch order (policy a) false valid accepts rejects (specialised hash a) := by
  rw [propertyExact]
  exact forall_congr' fun _ => forall_congr' fun _ => OrderPolicy.splitEquivalent ..

/-- Restrict a witness to its action. The two directions reuse the very same
    transaction and policy, so an enabled sibling cannot supply the witness. -/
private theorem witnessExact (a : Action) (guard : ScriptContext → (List TxOut → Bool) → Prop) :
    (∃ p : {p : Input target // p.action = a}, guard (context hash p.val) (allowed p.val)) ↔
      a ∈ TxM019.actions target ∧ ∃ x, guard (specialised hash a x) (policy a x) := by
  rw [← (familyExact hash a).1, ← (familyExact hash a).2]
  constructor
  · rintro ⟨⟨⟨_, p, enabled⟩, rfl⟩, h⟩
    exact ⟨enabled, p, h⟩
  · rintro ⟨enabled, p, h⟩
    exact ⟨⟨⟨a, p, enabled⟩, rfl⟩, h⟩

theorem baselineSupportExact (a : Action) :
    OrderPolicy.baselineWitness valid accepts
      (fun p : {p : Input target // p.action = a} => context hash p.val) ↔
    a ∈ TxM019.actions target ∧ OrderPolicy.baselineWitness valid accepts (specialised hash a) :=
  witnessExact target hash a (fun c _ => valid c = true ∧ accepts c)

theorem branchSupportExact (a : Action) (permitted : Bool) :
    OrderPolicy.applicability order (fun p => allowed p.val) permitted valid accepts
      (fun p : {p : Input target // p.action = a} => context hash p.val) ↔
    a ∈ TxM019.actions target ∧
      OrderPolicy.applicability order (policy a) permitted valid accepts (specialised hash a) :=
  witnessExact target hash a fun c check =>
    valid c = true ∧ accepts c ∧ check c.scriptContextTxInfo.txInfoOutputs = true ∧
    valid (order.apply c) = true ∧
    (order.apply c).scriptContextTxInfo.txInfoOutputs ≠ c.scriptContextTxInfo.txInfoOutputs ∧
    check (order.apply c).scriptContextTxInfo.txInfoOutputs = permitted

end Formal.Universal.Properties.UP015.Tests.OrderFamilies
