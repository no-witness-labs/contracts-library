import Formal.Universal.Properties.UP000.Tests.SharedFamily
import Formal.Universal.Properties.UP012.Tests.SignerWidth

/-! Exactly which inputs of the optional-prefix comparison are in the shared family?
    The original builders keep a symbolic script credential. Neither signer choice
    changes that credential. -/

namespace Formal.Universal.Properties.UP012.Tests.TargetedPair

open CardanoLedgerApi.V3 (PubKeyHash ScriptContext)
open PlutusCore.ByteString (ByteString)
open TxModels
open SignerWidth (optional)
open UP000.Tests.SharedFamily (ofShape)
open Support (signatoriesOf)

variable {α : Type} (base : α → ScriptContext) (shape : α → SpendingShape.Shape)

abbrev Input (α : Type) := α × Option PubKeyHash

def embed (p : Input α) : TxM016.Leaves :=
  ofShape (shape p.1) (signatoriesOf (optional base p))

def Preserves : Prop :=
  ∀ p : Input α, TxM016.spend (shape p.1).script (embed base shape p) = optional base p

theorem spend : Preserves TxM009.spend TxM020.singlePayout := by
  rintro ⟨p, _ | key⟩ <;> rfl

theorem claim : Preserves TxM007.claim TxM018.vestingClaim := by
  rintro ⟨p, _ | key⟩ <;> rfl

private def credential (c : ScriptContext) :=
  c.scriptContextTxInfo.txInfoInputs.head?.map fun input =>
    input.txInInfoResolved.txOutAddress.addressCredential

private theorem bound (hash : ByteString) (p : TxM016.Leaves) :
    credential (TxM016.spend hash p) = some (.ScriptCredential hash) := by
  rcases p with ⟨_, _, _, _, _, _, _, _, fee, _, _⟩
  cases fee <;> rfl

variable (same : Preserves base shape) (hash : ByteString)
include same

/-- Matching the target hash is necessary even if a different shared input
    is allowed. When it matches, the same mapping preserves the whole edit. -/
theorem representable (p : Input α) :
    (∃ q, TxM020.spend hash .shared q = optional base p ∧
      withoutFirstSigner (TxM020.spend hash .shared q) = withoutFirstSigner (optional base p)) ↔
    (shape p.1).script = hash := by
  constructor
  · rintro ⟨q, h, _⟩
    have eq := congrArg credential ((same p).trans h.symm)
    change credential (TxM016.spend _ _) = credential (TxM016.spend hash q) at eq
    rw [bound, bound] at eq
    cases eq
    rfl
  · intro h
    subst hash
    exact ⟨embed base shape p, same p, congrArg withoutFirstSigner (same p)⟩

/-- A wider universal restricts to the matching slice. A guard witness
    transfers in the other direction. No signer policy is assumed. -/
theorem transfer (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop) :
    let src := fun p : {p : Input α // (shape p.1).script = hash} => optional base p.val
    let dst := TxM020.spend hash .shared
    (statement valid accepts rejects dst → statement valid accepts rejects src) ∧
    (applicability valid accepts src → applicability valid accepts dst) := by
  constructor
  · intro all p
    obtain ⟨q, exactCtx, _⟩ := (representable base shape same hash p.val).2 p.property
    simpa only [exactCtx] using all q
  · rintro ⟨p, h⟩
    obtain ⟨q, exactCtx, _⟩ := (representable base shape same hash p.val).2 p.property
    exact ⟨q, by simpa only [exactCtx] using h⟩

end Formal.Universal.Properties.UP012.Tests.TargetedPair
