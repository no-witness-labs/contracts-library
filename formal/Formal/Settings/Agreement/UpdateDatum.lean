import Formal.Settings.Agreement.Decoding
import Formal.Settings.Agreement.PendingPair

/-!
# SET-020: remaining constructor obligations

The raw-input claim below uses the pinned spend handler and the same
5,000,000-step limit as the other agreement proofs. Close is subject to
redeemer decoding only. The linked-output result uses separate ledger premises.
-/

set_option autoImplicit false

namespace Formal.Settings.Agreement.UpdateDatum

open PlutusCore.Data (Data)
open CardanoLedgerApi.V3 (ScriptContext TxOutRef Datum)
open Formal.Common (validatorRejects)
open Formal.Settings.Spec
open Formal.Settings.Script (spendValidator)
open Formal.Settings.TxBuilder (fixedParams)
open Formal.Settings.Agreement.Decoding
open Formal.Settings.Agreement.PendingPair

/-- Undecodable constructors beyond the checked cases. Propose still has
a current value. Apply still has a pending value and an integer deadline.
Neither case assumes that the compiled handler accepts the transaction. -/
def RemainingConstructor (r : SpendRedeemer) (tag : Int) (fields : List Data) : Prop :=
  ¬ Common.DatumEncoding tag fields ∧
  match r with
  | .propose _ => fields ≠ []
  | .apply _ => ApplyPayloads fields
  | .close => False

/-- This is exactly the undecodable update case outside `constructor_agrees`. -/
theorem remaining_iff {r : SpendRedeemer} {tag : Int} {fields : List Data} :
    RemainingConstructor r tag fields ↔
      datumOfData (.Constr tag fields) = none ∧ r ≠ .close ∧ ¬ MissingUpdateField r fields := by
  rw [Common.constructor_fails_iff]
  cases r <;> simp [RemainingConstructor, MissingUpdateField]

/-- Proving rejection for the two remaining constructor families is necessary
and sufficient for the full SET-020 claim on arbitrary spending contexts. -/
theorem set020_iff_remaining :
    (∀ (ctx : ScriptContext) (ref : TxOutRef) (raw : Option Datum),
      ctx.scriptContextScriptInfo = .SpendingScript ref raw →
      (spendRedeemerOf ctx = none ∨
        (spendRedeemerOf ctx ≠ some .close ∧ spendDatumOf ctx = none)) →
      validatorRejects ctx spendValidator) ↔
    (∀ (ctx : ScriptContext) (ref : TxOutRef) (r : SpendRedeemer) (tag : Int) (fields : List Data),
      ctx.scriptContextScriptInfo = .SpendingScript ref (some (.Constr tag fields)) →
      spendRedeemerOf ctx = some r → RemainingConstructor r tag fields →
      validatorRejects ctx spendValidator) := by
  constructor
  · intro h ctx ref r tag fields hsi hr hrem
    obtain ⟨hd, hu, _⟩ := remaining_iff.mp hrem
    exact h ctx ref _ hsi (.inr ⟨by simpa [hr] using hu, by simpa [spendDatumOf, hsi] using hd⟩)
  · intro h ctx ref raw hsi hbad
    rcases hbad with hr | ⟨hu, hd⟩
    · exact reject_bad_redeemer hsi hr
    have hm : specAccepts fixedParams ctx = false :=
      Common.reject_malformed_spend hsi (.inl hd)
    by_cases hc : ∃ tag fields, raw = some (.Constr tag fields)
    · obtain ⟨tag, fields, rfl⟩ := hc
      cases hr : spendRedeemerOf ctx with
      | none => exact reject_bad_redeemer hsi hr
      | some r =>
        have hdec : datumOfData (.Constr tag fields) = none := by
          simpa [spendDatumOf, hsi] using hd
        by_cases hmiss : MissingUpdateField r fields
        · intro ha
          have hs := (constructor_agrees hsi hr hdec hmiss).1 ha
          simp [hm] at hs
        · exact h ctx ref r tag fields hsi hr
            (remaining_iff.mpr ⟨hdec, by simpa [hr] using hu, hmiss⟩)
    · have hnc : ∀ tag fields, raw ≠ some (.Constr tag fields) :=
        fun tag fields he => hc ⟨tag, fields, he⟩
      intro ha
      have hs := (decoding_agrees hsi (.inr ⟨hu, hnc⟩)).1 ha
      simp [hm] at hs

/-- A live datum has one of the two exact field layouts. Both setting
values stay arbitrary Data. Only the deadline has to be an integer. -/
def LiveFields (fields : List Data) : Prop :=
  ∃ c, fields = [c, .Constr 1 [], .Constr 1 []] ∨
    ∃ n t, fields = [c, .Constr 0 [n], .Constr 0 [.I t]]

/-- For a linked SET-019 output the raw constructor has tag zero, exactly
three fields, and the idle or pending layout. This uses only the link and
inline delivery premises, independently of acceptance by the next spend. -/
theorem linked_spend_encoding {producer spend : ScriptContext} {outIx : Int}
    (houtput : WellFormedAt producer outIx)
    (hlink : outputAt producer.scriptContextTxInfo.txInfoOutputs outIx = ownInputOf spend)
    (hinline : ∀ o raw, ownInputOf spend = some o → o.txOutDatum = .OutputDatum raw →
      ∃ ref, spend.scriptContextScriptInfo = .SpendingScript ref (some raw)) :
    ∃ ref fields, spend.scriptContextScriptInfo = .SpendingScript ref (some (.Constr 0 fields)) ∧
      LiveFields fields := by
  obtain ⟨o, ho, d, hd, hw⟩ := houtput
  rw [hlink] at ho
  obtain ⟨ref, hsi⟩ := hinline o _ ho hd
  rcases d with ⟨c, _ | n, _ | t⟩ <;> simp [Properties.MultiTx.WellFormed] at hw
  · exact ⟨ref, _, hsi, c, .inl rfl⟩
  · exact ⟨ref, _, hsi, c, .inr ⟨n, t, rfl⟩⟩

/-- Both linked layouts exclude every remaining SET-020 constructor case. -/
theorem live_fields_exclude_remaining {fields : List Data} (hlive : LiveFields fields)
    (r : SpendRedeemer) : ¬ RemainingConstructor r 0 fields := by
  rintro ⟨hbad, _⟩
  apply hbad
  rcases hlive with ⟨c, rfl | ⟨n, t, rfl⟩⟩
  · exact ⟨rfl, c, _, _, rfl, .inl rfl, .inl rfl⟩
  · exact ⟨rfl, c, _, _, rfl, .inr ⟨n, rfl⟩, .inr ⟨t, rfl⟩⟩

/-- When both payloads are present, the decoder only needs the outer tag
and the three lists to end exactly where expected. -/
private theorem apply_encoding_iff {tag t : Int} {c x : Data} {xs ys rest : List Data} :
    Common.DatumEncoding tag (c :: .Constr 0 (x :: xs) :: .Constr 0 (.I t :: ys) :: rest) ↔
      tag = 0 ∧ xs = [] ∧ ys = [] ∧ rest = [] := by
  simp [Common.DatumEncoding, and_assoc, and_left_comm, and_comm]

/-- Apply is now open exactly for a wrong outer tag or extra fields in
the datum, pending value or deadline constructor. -/
theorem remaining_apply_iff {outIx tag : Int} {fields : List Data} :
    RemainingConstructor (.apply outIx) tag fields ↔
      ∃ c x t xs ys rest, fields = c :: .Constr 0 (x :: xs) :: .Constr 0 (.I t :: ys) :: rest ∧
        (tag ≠ 0 ∨ xs ≠ [] ∨ ys ≠ [] ∨ rest ≠ []) := by
  constructor
  · rintro ⟨hbad, hp⟩
    change ApplyPayloads fields at hp
    obtain ⟨c, x, t, xs, ys, rest, rfl⟩ := hp
    refine ⟨c, x, t, xs, ys, rest, rfl, ?_⟩
    simpa only [apply_encoding_iff, Decidable.not_and_iff_not_or_not, ne_eq] using hbad
  · rintro ⟨c, x, t, xs, ys, rest, rfl, hbad⟩
    refine ⟨?_, ?_⟩
    · simpa only [apply_encoding_iff, Decidable.not_and_iff_not_or_not, ne_eq] using hbad
    · exact ⟨c, x, t, xs, ys, rest, rfl⟩

end Formal.Settings.Agreement.UpdateDatum
