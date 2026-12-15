import Formal.Universal.Properties.UP012.WitnessSearch

namespace Formal.Universal.Properties.UP012.Tests.SignerWidth

open CardanoLedgerApi.V3 (PubKeyHash ScriptContext)
open Support (signatoriesOf withSignatories)

variable {α : Type} (base : α → ScriptContext)

/-- Prepend one key without changing the action's inputs, payments or original signers. -/
def prefixed (p : α × PubKeyHash) : ScriptContext :=
  let ctx := base p.1
  withSignatories ctx (p.2 :: signatoriesOf ctx)

def optional (p : α × Option PubKeyHash) : ScriptContext :=
  match p.2 with
  | none => base p.1
  | some k => prefixed base (p.1, k)

theorem original (p : α) :
    optional base (p, none) = base p ∧
    withoutFirstSigner (optional base (p, none)) = withoutFirstSigner (base p) :=
  ⟨rfl, rfl⟩

theorem removePrefix (p : α) (k : PubKeyHash) :
    optional base (p, some k) = prefixed base (p, k) ∧
    withoutFirstSigner (optional base (p, some k)) = base p :=
  ⟨rfl, rfl⟩

/-- Adding a key to a fixed-length signer list leaves the original family. -/
theorem distinct {width : Nat} (count : ∀ p, (signatoriesOf (base p)).length = width)
    (p q : α) (k : PubKeyHash) : prefixed base (p, k) ≠ base q := by
  intro same
  have h := congrArg (fun c => (signatoriesOf c).length) same
  change (signatoriesOf (base p)).length + 1 = (signatoriesOf (base q)).length at h
  rw [count p, count q] at h
  exact Nat.succ_ne_self width h

variable (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop)

/-- The original proof covers only the first conjunct. -/
theorem statement_iff :
    statement valid accepts rejects (optional base) ↔
      statement valid accepts rejects base ∧ statement valid accepts rejects (prefixed base) := by
  constructor
  · intro h
    exact ⟨fun p => h (p, none), fun p => h (p.1, some p.2)⟩
  · rintro ⟨single, extra⟩ ⟨p, _ | k⟩
    · exact single p
    · exact extra (p, k)

/-- Support for the union alone cannot show that the added case is reachable. -/
theorem applicability_iff :
    applicability valid accepts (optional base) ↔
      applicability valid accepts base ∨ applicability valid accepts (prefixed base) := by
  constructor
  · rintro ⟨⟨p, _ | k⟩, h⟩
    · exact .inl ⟨p, h⟩
    · exact .inr ⟨(p, k), h⟩
  · rintro (⟨p, h⟩ | ⟨⟨p, k⟩, h⟩)
    · exact ⟨(p, none), h⟩
    · exact ⟨(p, some k), h⟩

end Formal.Universal.Properties.UP012.Tests.SignerWidth
