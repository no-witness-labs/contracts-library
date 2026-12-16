import Formal.Universal.Properties.UP012.Tests.TargetedPair
import Formal.Universal.TxModels.Receipt

namespace Formal.Universal.Properties.UP012.Tests.TargetedActions

open TxModels TargetedPair
open CardanoLedgerApi.V3 (PubKeyHash ScriptContext)
open PlutusCore.ByteString (ByteString)
open SignerWidth (optional)
open UP000.Tests.SharedFamily (ofShape)

/-- The matching-target criterion for Spend and Claim also applies to Cancel. -/
theorem cancel : Preserves TxM008.cancel TxM018.vestingCancel := by
  rintro ⟨p, _ | key⟩ <;> rfl

/-- Preserve the complete transaction and edit with either signer choice. -/
def Covered (hash : ByteString) (c : ScriptContext) : Prop :=
  ∀ k : Option PubKeyHash, ∃ q,
    TxM020.spend hash .shared q = optional id (c, k) ∧
    withoutFirstSigner (TxM020.spend hash .shared q) = withoutFirstSigner (optional id (c, k))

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

end Formal.Universal.Properties.UP012.Tests.TargetedActions
