import Formal.Universal.Properties.UP012.Tests.SignerWidth
import Formal.Universal.Properties.UP012.SignerPosition
import Formal.Universal.TxModels.Receipt
import Formal.Universal.Properties.ContinuationCheck

namespace Formal.Universal.Properties.UP012.Tests.ReceiptSigners

open CardanoLedgerApi.V3 (PubKeyHash ScriptContext)
open PlutusCore.ByteString (ByteString)
open TxModels.Receipt (Action Leaves context)
open Support (signatoriesOf)
open SignerWidth (prefixed)

section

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

end

open CardanoLedgerApi.V3 (validScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open PlutusCore.UPLC.Term (Program)
open Support (ledgerFuel)
open ContinuationCheck (accepts rejects bytes isUnit unitSound)

local elab "receiptTarget%" : term => TxModels.OutputAcceptance.frozenTarget TxModels.Receipt.compiledCode
private def target : Program × ByteString := receiptTarget%

/-- The conclusion concerns the full action family, with independent payment keys,
    both output orders and every signer list. -/
def supportedFailure (a : Action) : Prop :=
  let base := context target.2 a
  let accept := accepts target.1 ledgerFuel
  applicability validScriptContext accept base ∧
    ¬ statement validScriptContext accept (rejects target.1 ledgerFuel) base

private def sample (reverse : Bool) : Leaves × PubKeyHash :=
  let x := bytes 28 3
  let y := bytes 28 4
  (⟨x, y, x, y, reverse, []⟩, bytes 28 1)

private def accepted (c : ScriptContext) : Bool :=
  validScriptContext c && isUnit (cekExecuteProgram target.1 [toTerm c] ledgerFuel)

private theorem ofSample (a : Action) (q : Leaves × PubKeyHash)
    (before : accepted (prefixed (context target.2 a) q) = true)
    (after : accepted (context target.2 a q.1) = true) : supportedFailure a := by
  obtain ⟨hv, ha⟩ := Bool.and_eq_true _ _ |>.mp before
  obtain ⟨hm, hb⟩ := Bool.and_eq_true _ _ |>.mp after
  have eq := signedEquivalence target.2 a validScriptContext
    (accepts target.1 ledgerFuel) (rejects target.1 ledgerFuel)
  refine ⟨eq.2.mpr (premises_apply _ _ _ q hv (unitSound _ ha) (List.cons_ne_nil _ _) hm), ?_⟩
  intro all
  exact acceptedRemoval_refutes target.1 ledgerFuel validScriptContext
    (prefixed (context target.2 a)) q hv (unitSound _ ha) (List.cons_ne_nil _ _) hm
    (unitSound _ hb) (eq.1.mp all)

theorem indexed : supportedFailure .indexed :=
  ofSample _ (sample false) (by native_decide) (by native_decide)

theorem unordered : supportedFailure .unordered :=
  ofSample _ (sample true) (by native_decide) (by native_decide)

end Formal.Universal.Properties.UP012.Tests.ReceiptSigners
