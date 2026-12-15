import Formal.Universal.Properties.UP012.WitnessSearch

namespace Formal.Universal.Properties.UP012.Tests.ClaimWidth

open CardanoLedgerApi.V3 (PubKeyHash ScriptContext)
open Support (signatoriesOf withSignatories)
open TxModels.TxM007 (ClaimLeaves claim)

/-- Only the signatory list changes. The fee input and payout still use the original signer. -/
def prefixed (p : ClaimLeaves × PubKeyHash) : ScriptContext :=
  withSignatories (claim p.1) [p.2, p.1.signer]

def optional (p : ClaimLeaves × Option PubKeyHash) : ScriptContext :=
  match p.2 with
  | none => claim p.1
  | some k => prefixed (p.1, k)

theorem original (p : ClaimLeaves) :
    optional (p, none) = claim p ∧
    withoutFirstSigner (optional (p, none)) = withoutFirstSigner (claim p) :=
  ⟨rfl, rfl⟩

theorem removePrefix (p : ClaimLeaves) (k : PubKeyHash) :
    optional (p, some k) = prefixed (p, k) ∧
    withoutFirstSigner (optional (p, some k)) = claim p :=
  ⟨rfl, rfl⟩

variable (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop)

/-- The original proof covers only the first conjunct. -/
theorem statement_iff :
    statement valid accepts rejects optional ↔
      statement valid accepts rejects claim ∧ statement valid accepts rejects prefixed := by
  constructor
  · intro h
    exact ⟨fun p => h (p, none), fun p => h (p.1, some p.2)⟩
  · rintro ⟨single, extra⟩ ⟨p, _ | k⟩
    · exact single p
    · exact extra (p, k)

/-- Support for the union alone cannot show that the added case is reachable. -/
theorem applicability_iff :
    applicability valid accepts optional ↔
      applicability valid accepts claim ∨ applicability valid accepts prefixed := by
  constructor
  · rintro ⟨⟨p, _ | k⟩, h⟩
    · exact .inl ⟨p, h⟩
    · exact .inr ⟨(p, k), h⟩
  · rintro (⟨p, h⟩ | ⟨⟨p, k⟩, h⟩)
    · exact ⟨(p, none), h⟩
    · exact ⟨(p, some k), h⟩

end Formal.Universal.Properties.UP012.Tests.ClaimWidth
