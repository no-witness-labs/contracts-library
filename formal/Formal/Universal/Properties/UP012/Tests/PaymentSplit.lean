import Formal.Universal.Properties.UP012.Tests.TargetedActions

/-! A test of one widening of the shared family. Only a second ADA key
    payment may split. The proof fields describe the domain of this
    comparison independently of validity and program behavior. -/

namespace Formal.Universal.Properties.UP012.Tests.PaymentSplit

open CardanoLedgerApi.V3 (PubKeyHash ScriptContext TxOut validScriptContext)
open PlutusCore.ByteString (ByteString)
open TxModels TargetedActions
open TxBuilder (ada toKey)
open Support (outputsOf withOutputs)
open OutputAcceptance (Case)
open ContinuationCheck (bytes)

structure Split (c : ScriptContext) where
  first : TxOut
  payee : PubKeyHash
  recipient : PubKeyHash
  keep : Int
  give : Int
  positive : 0 < keep ∧ 0 < give
  source : outputsOf c = [first, toKey payee (ada (keep + give))]

def Split.apply {c : ScriptContext} (s : Split c) : ScriptContext :=
  withOutputs c [s.first, toKey s.payee (ada s.keep), toKey s.recipient (ada s.give)]

variable (hash : ByteString)

abbrev Input := (p : TxM016.Leaves) × Option (Split (TxM016.spend hash p))

def spend (p : Input hash) : ScriptContext :=
  match p.2 with
  | none => TxM016.spend hash p.1
  | some s => s.apply

def Includes (c : ScriptContext) : Prop :=
  ∃ q, spend hash q = c ∧ withoutFirstSigner (spend hash q) = withoutFirstSigner c

theorem original (p : TxM016.Leaves) : Includes hash (TxM020.spend hash .shared p) :=
  ⟨⟨p, none⟩, rfl, rfl⟩

theorem split {c : ScriptContext} (base : Represented hash c) (s : Split c) :
    Includes hash s.apply := by
  obtain ⟨p, rfl, _⟩ := base
  exact ⟨⟨p, some s⟩, rfl, rfl⟩

/-- Every split is genuinely outside the original one- or two-output family. -/
theorem distinct {c : ScriptContext} (s : Split c) : ¬ Represented hash s.apply := by
  rintro ⟨p, ctx, _⟩
  have count := congrArg (fun x => (outputsOf x).length) ctx
  change (outputsOf (TxM016.spend hash p)).length = 3 at count
  rcases p with ⟨_, _, _, _, _, _, _, _, _ | extra, _ | _, _⟩ <;> cases count

/-- Adding these inputs cannot remove an existing premise or refutation. -/
theorem transfer (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop) :
    (statement valid accepts rejects (spend hash) →
      statement valid accepts rejects (TxM016.spend hash)) ∧
    (applicability valid accepts (TxM016.spend hash) →
      applicability valid accepts (spend hash)) := by
  constructor
  · exact fun h p => h ⟨p, none⟩
  · rintro ⟨p, h⟩
    exact ⟨⟨p, none⟩, h⟩

theorem three (a : OrderActions.Action) (ha : a = .update ∨ a = .ratify) :
    Includes hash (OrderActions.spend hash a threePayments) := by
  let c := OrderActions.spend hash a (OrderActions.orderWitness a)
  let s : Split c := {
    first := toKey (bytes 28 7) (ada 2000000)
    payee := bytes 28 8, recipient := bytes 28 9
    keep := 1500000, give := 1500000
    positive := by decide
    source := by rcases ha with rfl | rfl <;> rfl }
  have h := split hash (committeeWitness hash a ha none) s
  rcases ha with rfl | rfl <;> exact h

/-- The added cases have their own qualifying input, outside the old model. -/
def gained (pin : Case) : Prop :=
  let c := OrderActions.spend pin.target.2 pin.action threePayments
  applicability validScriptContext (OutputAcceptance.accepts pin) (fun _ : Unit => c) ∧
    ¬ Represented pin.target.2 c ∧ Includes pin.target.2 c

theorem update : gained .update :=
  ⟨updateOutside.1, updateOutside.2, three _ .update (.inl rfl)⟩

theorem ratify : gained .ratify :=
  ⟨ratifyOutside.1, ratifyOutside.2, three _ .ratify (.inr rfl)⟩

end Formal.Universal.Properties.UP012.Tests.PaymentSplit
