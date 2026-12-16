import Formal.Universal.Properties.UP012.Tests.PaymentSplit

/-! Data-only inputs for the optional payment split. An ineligible request
    leaves the original context unchanged. Compare images, since multiple
    requests may denote the same transaction. -/

namespace Formal.Universal.Properties.UP012.Tests.SplitInputs

open CardanoLedgerApi.V3 (PubKeyHash ScriptContext)
open PlutusCore.ByteString (ByteString)
open TxModels TxBuilder
open Support (outputsOf withOutputs)
open PaymentSplit (Split)

structure Request where
  recipient : PubKeyHash
  give : Int

/-- Match the entire second output, including the two empty ADA names.
    In particular a payment with another asset cannot be split. -/
def applyRequest (c : ScriptContext) (r : Request) : ScriptContext :=
  match outputsOf c with
  | [first, ⟨⟨.PubKeyCredential payee, none⟩, [(.B policy, .Map [(.B name, .I amount)])],
      .NoOutputDatum, none⟩] =>
    let keep := amount - r.give
    if policy = "" ∧ name = "" ∧ 0 < keep ∧ 0 < r.give then
      withOutputs c [first, toKey payee (ada keep), toKey r.recipient (ada r.give)]
    else c
  | _ => c

def build (c : ScriptContext) : Option Request → ScriptContext
  | none => c
  | some r => applyRequest c r

structure Leaves where
  base : TxM016.Leaves
  request : Option Request

def spend (hash : ByteString) (p : Leaves) : ScriptContext :=
  build (TxM016.spend hash p.base) p.request

def spec (c : ScriptContext) : Option (Split c) → ScriptContext
  | none => c
  | some s => s.apply

def encode {c : ScriptContext} : Option (Split c) → Option Request
  | none => none
  | some s => some ⟨s.recipient, s.give⟩

/-- Either the source is unchanged or the split uses the requested key and amount. -/
theorem sound (c : ScriptContext) (r : Option Request) :
    ∃ s, build c r = spec c s ∧ (s = none ∨ encode s = r) := by
  rcases r with _ | ⟨recipient, give⟩
  · exact ⟨none, rfl, .inl rfl⟩
  simp only [build, applyRequest]
  split
  · rename_i first payee policy name amount eq
    split
    · rename_i h
      obtain ⟨rfl, rfl, positive⟩ := h
      refine ⟨some ⟨first, payee, recipient, amount - give, give, positive, ?_⟩, rfl, .inr rfl⟩
      rw [Int.sub_add_cancel]
      exact eq
    · exact ⟨none, rfl, .inl rfl⟩
  · exact ⟨none, rfl, .inl rfl⟩

theorem complete (c : ScriptContext) (s : Option (Split c)) :
    build c (encode s) = spec c s := by
  cases s with
  | none => rfl
  | some s =>
    simp only [encode, build, applyRequest, s.source, toKey, keyAddress, ada]
    simp [s.positive.1, s.positive.2, spec, Split.apply, toKey, keyAddress, ada]

variable (hash : ByteString)

/-- Both directions preserve every transaction field. -/
theorem toSpec (p : Leaves) : ∃ q, spend hash p = PaymentSplit.spend hash q := by
  obtain ⟨s, eq, _⟩ := sound (TxM016.spend hash p.base) p.request
  exact ⟨⟨p.base, s⟩, by cases s <;> exact eq⟩

theorem fromSpec (q : PaymentSplit.Input hash) :
    spend hash ⟨q.1, encode q.2⟩ = PaymentSplit.spend hash q := by
  rcases q with ⟨p, s⟩
  have eq := complete (TxM016.spend hash p) s
  cases s <;> exact eq

theorem exactEdit (c : ScriptContext) :
    (∃ p, spend hash p = c ∧ withoutFirstSigner (spend hash p) = withoutFirstSigner c) ↔
      PaymentSplit.Includes hash c := by
  constructor
  · rintro ⟨p, rfl, _⟩
    obtain ⟨q, eq⟩ := toSpec hash p
    exact ⟨q, eq.symm, congrArg withoutFirstSigner eq.symm⟩
  · rintro ⟨q, rfl, _⟩
    exact ⟨_, fromSpec hash q, congrArg withoutFirstSigner (fromSpec hash q)⟩

theorem equivalent (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop) :
    (statement valid accepts rejects (spend hash) ↔
      statement valid accepts rejects (PaymentSplit.spend hash)) ∧
    (applicability valid accepts (spend hash) ↔
      applicability valid accepts (PaymentSplit.spend hash)) := by
  constructor
  · constructor
    · intro all q
      rw [← fromSpec hash q]
      exact all _
    · intro all p
      obtain ⟨q, eq⟩ := toSpec hash p
      rw [eq]
      exact all q
  · constructor
    · rintro ⟨p, h⟩
      obtain ⟨q, eq⟩ := toSpec hash p
      exact ⟨q, by rw [← eq]; exact h⟩
    · rintro ⟨q, h⟩
      exact ⟨⟨q.1, encode q.2⟩, by rw [fromSpec]; exact h⟩

/-- The two gained contexts supply their own premises on the executable inputs. -/
theorem gained (pin : OutputAcceptance.Case) (h : PaymentSplit.gained pin) :
    ∃ p, spend pin.target.2 p = OrderActions.spend pin.target.2 pin.action TargetedActions.threePayments ∧
      applicability CardanoLedgerApi.V3.validScriptContext (OutputAcceptance.accepts pin)
        (fun _ : Unit => spend pin.target.2 p) := by
  obtain ⟨p, eq, _⟩ := (exactEdit pin.target.2 _).2 h.2.2
  exact ⟨p, eq, by rw [eq]; exact h.1⟩

example := gained .update PaymentSplit.update
example := gained .ratify PaymentSplit.ratify

end Formal.Universal.Properties.UP012.Tests.SplitInputs
