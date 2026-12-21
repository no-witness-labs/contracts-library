import Formal.Universal.Properties.UP012.Tests.TargetedPair
import Formal.Universal.TxModels.Receipt
import Formal.Universal.TxModels.OrderActions
import Formal.Universal.TxModels.OutputAcceptance
import Formal.Universal.TxModels.Definitions.TxM014
import Formal.Universal.Support.CandidateHelpers
import Formal.Universal.Properties.ContinuationCheck

namespace Formal.Universal.Properties.UP012.Tests.TargetedActions

open TxModels TargetedPair
open CardanoLedgerApi.V3 (PubKeyHash ScriptContext TxOut validScriptContext)
open PlutusCore.ByteString (ByteString)
open SignerWidth (optional)
open UP000.Tests.SharedFamily (ofShape)
open Support (outputsOf signatoriesOf)
open ContinuationCheck (bytes)

/-- The matching-target criterion for Spend and Claim also applies to Cancel. -/
theorem cancel : Preserves TxM008.cancel TxM018.vestingCancel := by
  rintro ⟨p, _ | key⟩ <;> rfl

/-- Preserve the complete transaction and edit. -/
def Represented (hash : ByteString) (c : ScriptContext) : Prop :=
  ∃ q, TxM020.spend hash .shared q = c ∧
    withoutFirstSigner (TxM020.spend hash .shared q) = withoutFirstSigner c

def Covered (hash : ByteString) (c : ScriptContext) : Prop :=
  ∀ k : Option PubKeyHash, Represented hash (optional id (c, k))

private theorem shape (s : SpendingShape.Shape) (signers : List PubKeyHash) {hash : ByteString}
    (bound : s.script = hash) : Covered hash (SpendingShape.context s signers) := by
  subst hash
  rintro (_ | key)
  · exact ⟨ofShape s signers, rfl, rfl⟩
  · exact ⟨ofShape s (key :: signers), rfl, rfl⟩

theorem receipt (hash : ByteString) (action : Receipt.Action) (p : Receipt.Leaves) :
    Covered hash (Receipt.context hash action p) := by
  unfold Receipt.context
  apply shape
  rfl

/- Use only the funding and transaction identifiers from the template.
   Replacing its outputs keeps every supported destination available. -/
private def funded (o : SpendingShape.Outputs) : TxM016.Leaves :=
  { TxM016.twoKeyPayments 5200000 200000 0 0 with outputs := o }

def payments (hash : ByteString) (o : SpendingShape.Outputs) :=
  outputsOf (TxM016.spend hash (funded o))

private def inputValues (c : ScriptContext) :=
  c.scriptContextTxInfo.txInfoInputs.map fun i => i.txInInfoResolved.txOutValue

private theorem fixed (hash : ByteString) (p : TxM016.Leaves)
    (funds : inputValues (TxM016.spend hash p) = [TxBuilder.ada 5200000])
    (fee : (TxM016.spend hash p).scriptContextTxInfo.txInfoFee = 200000) :
    outputsOf (TxM016.spend hash p) = payments hash p.outputs := by
  rcases p with ⟨_, _, _, _, _, own, cost, _ | asset, _ | extra, outputs, _⟩ <;>
    cases funds
  change cost = 200000 at fee
  subst cost
  rfl

/-- Update and Ratify allow arbitrary lists. Exactly the lists produced
    at the same funding and fee transfer to the shared family. -/
theorem committee (hash : ByteString) (a : OrderActions.Action) (ha : a = .update ∨ a = .ratify)
    (os : List TxOut) (k : Option PubKeyHash) :
    Represented hash (optional (OrderActions.spend hash a) (os, k)) ↔
      ∃ o, payments hash o = os := by
  constructor
  · rintro ⟨p, ctx, _⟩
    change TxM016.spend hash p = _ at ctx
    refine ⟨p.outputs, ?_⟩
    have same := fixed hash p (by rw [ctx]; rcases ha with rfl | rfl <;> cases k <;> rfl)
      (by rw [ctx]; rcases ha with rfl | rfl <;> cases k <;> rfl)
    rw [← same, ctx]
    rcases ha with rfl | rfl <;> cases k <;> rfl
  · rintro ⟨o, rfl⟩
    let c := OrderActions.spend hash a (payments hash o)
    let s := { (funded o).shape hash with
      redeemer := c.scriptContextRedeemer
      datum := .Constr 0 [.B (bytes 28 3), .B (bytes 28 4), .B (bytes 28 5)] }
    have h := shape s (signatoriesOf c) (hash := hash) rfl k
    rcases ha with rfl | rfl <;> cases k <;> exact h

/-- The existing two-payment controls are represented with either signer choice. -/
theorem committeeWitness (hash : ByteString) (a : OrderActions.Action)
    (ha : a = .update ∨ a = .ratify) :
    Covered hash (OrderActions.spend hash a (OrderActions.orderWitness a)) := by
  intro k
  apply (committee hash a ha _ k).2
  refine ⟨.two (.key (bytes 28 7)) 2000000 0 (.key (bytes 28 8)), ?_⟩
  rcases ha with rfl | rfl <;> rfl

/-- A context outside this output count cannot transfer, regardless of the guard. -/
theorem committeeCount (hash : ByteString) (a : OrderActions.Action)
    (ha : a = .update ∨ a = .ratify) (os : List TxOut) (k : Option PubKeyHash)
    (h : Represented hash (optional (OrderActions.spend hash a) (os, k))) :
    os.length = 1 ∨ os.length = 2 := by
  obtain ⟨o, rfl⟩ := (committee hash a ha os k).1 h
  cases o
  · exact .inl rfl
  · exact .inr rfl

section

open TxBuilder (toKey ada)
open OutputAcceptance (Case)

/-- Split the second payment in the original control. Keep the first
    payment, total value, fee, action and original signer list. -/
def threePayments : List TxOut :=
  [toKey (bytes 28 7) (ada 2000000), toKey (bytes 28 8) (ada 1500000),
   toKey (bytes 28 9) (ada 1500000)]

/-- The very same context qualifies for UP-012 and lies outside the shared profile. -/
def outsideShared (pin : Case) : Prop :=
  let c := OrderActions.spend pin.target.2 pin.action threePayments
  applicability validScriptContext (OutputAcceptance.accepts pin) (fun _ : Unit => c) ∧
    ¬ Represented pin.target.2 c

private theorem qualify (pin : Case) (ha : pin.action = .update ∨ pin.action = .ratify)
    (forms : let c := OrderActions.spend pin.target.2 pin.action threePayments
      validScriptContext c = true ∧ signatoriesOf c ≠ [] ∧
      validScriptContext (withoutFirstSigner c) = true) : outsideShared pin := by
  refine ⟨⟨(), forms.1, OutputAcceptance.accepted pin _ threePayments, forms.2⟩, ?_⟩
  intro same
  have count := committeeCount pin.target.2 pin.action ha threePayments none same
  exact (by decide : ¬ (threePayments.length = 1 ∨ threePayments.length = 2)) count

theorem updateOutside : outsideShared .update :=
  qualify .update (.inl rfl) (by native_decide)

theorem ratifyOutside : outsideShared .ratify :=
  qualify .ratify (.inr rfl) (by native_decide)

end

theorem rotate (hash : ByteString) (p : TxM014.Leaves) :
    Covered hash (TxM014.rotate hash p) := by
  unfold TxM014.rotate
  apply shape
  rfl

end Formal.Universal.Properties.UP012.Tests.TargetedActions
