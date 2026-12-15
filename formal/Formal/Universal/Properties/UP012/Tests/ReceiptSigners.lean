import Formal.Universal.Properties.UP012.Tests.SignerWidth
import Formal.Universal.Properties.UP012.SignerPosition
import Formal.Universal.TxModels.Receipt

namespace Formal.Universal.Properties.UP012.Tests.ReceiptSigners

open CardanoLedgerApi.V3 (PubKeyHash ScriptContext)
open PlutusCore.ByteString (ByteString)
open TxModels.Receipt (Action Leaves context)
open Support (signatoriesOf)
open SignerWidth (prefixed)

variable (hash : ByteString) (action : Action)
  (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop)

/-- An unsigned receipt can be accepted but cannot exercise first-signer removal. -/
theorem unsigned :
    ¬ applicability valid accepts (fun p : Leaves => context hash action {p with signers := []}) := by
  rw [← applicabilityAt_zero]
  exact unsigned_inapplicable _ _ _ _ (fun _ => rfl)

/-- The existing receipt model already permits every list. The prefix construction
    selects its nonempty lists and preserves the exact context after removal. -/
theorem prefixExact (p : Leaves) (k : PubKeyHash) :
    prefixed (context hash action) (p, k) = context hash action {p with signers := k :: p.signers} ∧
    withoutFirstSigner (prefixed (context hash action) (p, k)) = context hash action p :=
  ⟨rfl, rfl⟩

theorem signedImage (p : Leaves) (signed : signatoriesOf (context hash action p) ≠ []) :
    ∃ q, prefixed (context hash action) q = context hash action p := by
  obtain ⟨primary, secondary, first, second, order, _ | ⟨k, ks⟩⟩ := p
  · exact absurd rfl signed
  · exact ⟨(⟨primary, secondary, first, second, order, ks⟩, k), rfl⟩

/-- This is exact for UP-012 because its guard excludes the empty list. -/
theorem signedEquivalence :
    (statement valid accepts rejects (context hash action) ↔
      statement valid accepts rejects (prefixed (context hash action))) ∧
    (applicability valid accepts (context hash action) ↔
      applicability valid accepts (prefixed (context hash action))) := by
  constructor
  · constructor
    · intro all q
      exact all {q.1 with signers := q.2 :: q.1.signers}
    · intro all p hv ha hs hm
      obtain ⟨q, hq⟩ := signedImage hash action p hs
      rw [← hq] at hv ha hs hm ⊢
      exact all q hv ha hs hm
  · constructor
    · rintro ⟨p, hv, ha, hs, hm⟩
      obtain ⟨q, hq⟩ := signedImage hash action p hs
      exact ⟨q, by rw [hq]; exact ⟨hv, ha, hs, hm⟩⟩
    · rintro ⟨q, hq⟩
      exact ⟨{q.1 with signers := q.2 :: q.1.signers}, hq⟩

end Formal.Universal.Properties.UP012.Tests.ReceiptSigners
