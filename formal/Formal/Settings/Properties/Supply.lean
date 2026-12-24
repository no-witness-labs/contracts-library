import Formal.Settings.Properties.Ledger

/-!
# Settings: token accounting across transactions

The UTxO set is a list of references paired with resolved outputs. A
transaction removes its inputs, adds its indexed outputs and preserves the
other entries. Ordering is immaterial. We count every token name under
the policy separately, since the burn rule does not check the name.
-/

set_option autoImplicit false

namespace Formal.Settings.Properties.Ledger

open CardanoLedgerApi.V3
open CardanoLedgerApi.V1.Value (valueOf)
open PlutusCore.Data (Data)
open Formal.Settings.Spec

/-- Units in a collection of unspent outputs, including unrelated outputs. -/
noncomputable def supply (p : Params) (policy : CurrencySymbol) (utxos : List TxInInfo) : Nat :=
  (utxos.map (fun i => nftUnits p policy i.txInInfoResolved)).sum

/-- Outputs indexed by the reference that a later transaction can spend. -/
noncomputable def created (tx : TxInfo) : List TxInInfo :=
  tx.txInfoOutputs.zipIdx.map (fun oi => ⟨⟨tx.txInfoId, oi.2⟩, oi.1⟩)

/-- Ledger assumptions used at launch and on every subsequent transaction. -/
structure Transition (p : Params) (policy : CurrencySymbol)
    (before : List TxInInfo) (tx : TxInfo) (after : List TxInInfo) : Prop where
  frame : ∃ unchanged, before.Perm (tx.txInfoInputs ++ unchanged) ∧
    after.Perm (created tx ++ unchanged)
  validMint : Contexts.validMintValue tx.txInfoMint = true
  conserved : ∀ name, NftConserved { p with tokenName := name } policy tx

variable {p : Params} {policy : CurrencySymbol} {before after : List TxInInfo} {tx : TxInfo}
  {i j : TxInInfo}

/-! ## Relating Settings checks to ledger quantities -/

/-- A valid V3 mint entry with one token under a policy gives the same
name and signed amount to both Settings and the ledger. -/
private theorem singleton_quantity_aux {policy prev : CurrencySymbol} {v : Value}
    {key : Data} {q : Int}
    (hv : Contexts.validMintValue.validCurrencySymbol v prev = true)
    (hm : mintedUnder policy v = [(key, Data.I q)]) :
    ∃ name : TokenName, key = Data.B name ∧ ∀ n : TokenName,
      valueOf policy n v = if n = name then q else 0 := by
  induction v generalizing prev with
  | nil => contradiction
  | cons e rest ih =>
    unfold Contexts.validMintValue.validCurrencySymbol at hv
    split at hv
    · contradiction
    · rename_i cs tn quantity tokens xs hshape
      simp only [Bool.and_eq_true] at hv
      cases hshape
      by_cases he : cs = policy
      · subst cs
        simp [mintedUnder] at hm
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
        refine ⟨tn, rfl, ?_⟩
        intro n
        simp [valueOf, valueOf.visit, valueOf.find_token]
      · have hm' : mintedUnder policy rest = [(key, Data.I q)] := by
          simpa [mintedUnder, he] using hm
        obtain ⟨name, hk, hn⟩ := ih hv.2 hm'
        refine ⟨name, hk, ?_⟩
        intro n
        simpa [valueOf, valueOf.visit, Ne.symm he] using hn n
    · contradiction

theorem singleton_quantity {policy : CurrencySymbol} {info : TxInfo} {key : Data} {q : Int}
    (hv : Contexts.validMintValue info.txInfoMint = true)
    (hm : mintedUnder policy info.txInfoMint = [(key, Data.I q)]) :
    ∃ name : TokenName, key = Data.B name ∧ ∀ n : TokenName,
      valueOf policy n info.txInfoMint = if n = name then q else 0 :=
  singleton_quantity_aux (prev := adaSymbol) hv hm

/-- On a canonical output, the Settings NFT check implies precisely one
unit after excluding lovelace. -/
theorem nftUnits_of_holdsOnlyNft {p : Params} {policy : CurrencySymbol} {o : TxOut}
    (hv : validTxOutValue o.txOutValue = true)
    (hnft : holdsOnlyNft policy p.tokenName o.txOutValue = true) :
    nftUnits p policy o = 1 := by
  unfold nftUnits
  unfold holdsOnlyNft at hnft
  rw [beq_iff_eq] at hnft
  unfold validTxOutValue at hv
  split at hv
  · rename_i n xs he
    rw [he] at hnft ⊢
    simp [withoutLovelace] at hnft ⊢
    simp only [Bool.and_eq_true] at hv
    have hrest := hv.2
    unfold CardanoLedgerApi.V1.Contexts.validTxOutValue.validCurrencySymbol at hrest
    split at hrest
    · contradiction
    · rename_i cs tn q tokens ys
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      have hne : cs ≠ "" := by
        intro h
        subst cs
        exact absurd hrest.1.1.1 (PlutusCore.ByteString.ByteString.lt_irrefl _)
      rw [List.filter_cons_of_pos (by simp; exact hne)] at hnft
      obtain ⟨hhead, _⟩ := List.cons.inj hnft
      rw [hhead]
      simp [valueOf, valueOf.visit, valueOf.find_token]
    · contradiction
  · contradiction

/-! ## UTxO accounting -/

private theorem supply_perm (h : before.Perm after) :
    supply p policy before = supply p policy after :=
  (h.map (fun i : TxInInfo => nftUnits p policy i.txInInfoResolved)).sum_nat

private theorem supply_append (a b : List TxInInfo) :
    supply p policy (a ++ b) = supply p policy a + supply p policy b := by
  simp [supply, List.sum_append_nat]

theorem supply_created (tx : TxInfo) :
    supply p policy (created tx) = outputUnits p policy tx := by
  unfold supply created outputUnits
  rw [List.map_map]
  change (tx.txInfoOutputs.zipIdx.map (nftUnits p policy ∘ Prod.fst)).sum = _
  rw [← List.map_map, List.zipIdx_map_fst]

theorem created_mem {ix : Int} {o : TxOut}
    (h : outputAt tx.txInfoOutputs ix = some o) :
    (⟨⟨tx.txInfoId, ix⟩, o⟩ : TxInInfo) ∈ created tx := by
  unfold outputAt at h
  split at h
  · contradiction
  · refine List.mem_map.mpr ⟨(o, ix.toNat), List.mk_mem_zipIdx_iff_getElem?.mpr h, ?_⟩
    simp [Int.toNat_of_nonneg (show 0 ≤ ix by omega)]

/-- A positive entry forces positive total supply. -/
theorem supply_pos {utxos : List TxInInfo} (hi : i ∈ utxos)
    (hpos : 0 < nftUnits p policy i.txInInfoResolved) : 0 < supply p policy utxos :=
  Nat.sum_pos_iff_exists_pos.mpr ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, hpos⟩

/-- At most one unit in total implies that any two holders are the same entry. -/
theorem unique_holder {utxos : List TxInInfo} (hcap : supply p policy utxos ≤ 1)
    (hi : i ∈ utxos) (hpi : 0 < nftUnits p policy i.txInInfoResolved)
    (hj : j ∈ utxos) (hpj : 0 < nftUnits p policy j.txInInfoResolved) :
    i = j ∧ nftUnits p policy i.txInInfoResolved = 1 := by
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hi
  have perm : (a ++ i :: b).Perm (i :: (a ++ b)) := List.perm_middle
  rw [supply_perm perm] at hcap
  change nftUnits p policy i.txInInfoResolved + supply p policy (a ++ b) ≤ 1 at hcap
  refine ⟨?_, by omega⟩
  rcases List.mem_cons.mp (perm.mem_iff.mp hj) with he | hrest
  · exact he.symm
  · have := supply_pos hrest hpj
    omega

theorem Transition.input_mem (h : Transition p policy before tx after)
    (hi : i ∈ tx.txInfoInputs) : i ∈ before := by
  obtain ⟨_, hbefore, _⟩ := h.frame
  exact hbefore.mem_iff.mpr (List.mem_append_left _ hi)

theorem Transition.output_mem (h : Transition p policy before tx after)
    (hi : i ∈ created tx) : i ∈ after := by
  obtain ⟨_, _, hafter⟩ := h.frame
  exact hafter.mem_iff.mpr (List.mem_append_left _ hi)

theorem Transition.input_bound (h : Transition p policy before tx after) (name : TokenName) :
    inputUnits { p with tokenName := name } policy tx ≤
      supply { p with tokenName := name } policy before := by
  obtain ⟨_, hbefore, _⟩ := h.frame
  rw [supply_perm hbefore, supply_append]
  exact Nat.le_add_right _ _

/-- Conservation on a transaction implies the signed change in total supply
across the whole UTxO set for every token name under the policy. -/
theorem Transition.balance (h : Transition p policy before tx after) (name : TokenName) :
    (supply { p with tokenName := name } policy after : Int) =
      (supply { p with tokenName := name } policy before : Int) +
        valueOf policy name tx.txInfoMint := by
  obtain ⟨unchanged, hbefore, hafter⟩ := h.frame
  rw [supply_perm hbefore, supply_perm hafter, supply_append, supply_append, supply_created]
  have hb := h.conserved name
  unfold NftConserved at hb
  unfold supply inputUnits at *
  simp only [Int.natCast_add] at *
  rw [hb]
  rw [Int.add_right_comm]

end Formal.Settings.Properties.Ledger
