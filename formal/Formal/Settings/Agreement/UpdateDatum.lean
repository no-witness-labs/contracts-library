import Formal.Settings.Properties.Ledger
import Formal.Settings.Agreement.Decoding
import Formal.Settings.Agreement.PendingPair

/-!
# SET-020: required spending fields and linked datum encoding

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

/-- The original, stronger full-decoding claim on arbitrary inputs is equivalent
to rejecting these two families. SET-020 now requires only the fields read. -/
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

/-- Both linked layouts exclude every noncanonical case above. -/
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

/-- For Apply the stronger decoder also checks the outer tag and excludes
extra fields in the datum, pending value or deadline constructor. -/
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

/-! ## Spending a SET-019 output by transaction id and index -/

open CardanoLedgerApi.V3 (findRedeemer)
open CardanoLedgerApi.V3.Contexts (validScriptInfo)
open Formal.Common (validatorAccepts)
open Formal.Settings.Properties.Ledger

/-- Reuse the output theorem for Mint, Propose or Apply. The spending
purpose identifies its producer by transaction id and output index.
The V3 script-info rule supplies the inline datum independently of whether
the validator accepts the spending transaction. -/
theorem referenced_spend_encoding {producer spend : ScriptContext}
    {outIx : Int} {raw : Option Datum}
    (houtput : WellFormedAt producer outIx)
    (hsi : spend.scriptContextScriptInfo =
      .SpendingScript ⟨producer.scriptContextTxInfo.txInfoId, outIx⟩ raw)
    (hv : validScriptInfo spend = true)
    (hledger : ResolvesOutputs producer.scriptContextTxInfo spend.scriptContextTxInfo) :
    ∃ fields, raw = some (.Constr 0 fields) ∧ LiveFields fields := by
  obtain ⟨hlink, hdatum⟩ := referenced_output hsi hv hledger
  have hinline : ∀ o data, ownInputOf spend = some o → o.txOutDatum = .OutputDatum data →
      ∃ ref, spend.scriptContextScriptInfo = .SpendingScript ref (some data) := by
    intro o data ho hd
    exact ⟨_, by rw [hsi, hdatum o data ho hd]⟩
  obtain ⟨ref, fields, hraw, hlive⟩ := linked_spend_encoding houtput hlink hinline
  rw [hsi] at hraw
  cases hraw
  exact ⟨fields, rfl, hlive⟩

/-- SET-020 for the recorded redeemer. Every accepted spend with valid
V3 script information has a decodable redeemer at the spending reference.
This result does not require any assumption about the producer. -/
theorem accepted_recorded_redeemer {spend : ScriptContext} {ref : TxOutRef} {raw : Option Datum}
    (hsi : spend.scriptContextScriptInfo = .SpendingScript ref raw)
    (hv : validScriptInfo spend = true)
    (ha : validatorAccepts spend spendValidator) :
    ∃ r, spendRedeemerOf spend = some r ∧
      findRedeemer (.Spending ref) spend.scriptContextTxInfo.txInfoRedeemers =
        some (spendRedeemerData r) := by
  cases hr : spendRedeemerOf spend with
  | none => exact False.elim (reject_bad_redeemer hsi hr ha)
  | some r =>
    have enc : spend.scriptContextRedeemer = spendRedeemerData r :=
      Common.spendRedeemerOfData_eq hr
    exact ⟨r, rfl, (valid_spend_input hsi hv).1.trans (congrArg some enc)⟩

/-! ## Required fields for arbitrary spending inputs -/

/-- Necessary fields in the datum supplied to the handler. The origin of the
datum and the encoding of unused fields are unrestricted. -/
def RequiredFields (r : SpendRedeemer) (raw : Option Datum) : Prop :=
  match r with
  | .propose _ => ∃ tag current tail, raw = some (.Constr tag (current :: tail))
  | .apply _ => ∃ tag fields, raw = some (.Constr tag fields) ∧ ApplyPayloads fields
  | .close => True

/-- SET-020. Acceptance requires a decodable redeemer and the fields its
action reads. No ledger, producer or full input decoding premise is needed. -/
theorem accepted_spend_fields {ctx : ScriptContext} {ref : TxOutRef} {raw : Option Datum}
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref raw)
    (ha : validatorAccepts ctx spendValidator) :
    ∃ r, spendRedeemerOf ctx = some r ∧ RequiredFields r raw := by
  cases hr : spendRedeemerOf ctx with
  | none => exact False.elim (reject_bad_redeemer hsi hr ha)
  | some r =>
    refine ⟨r, rfl, ?_⟩
    by_cases hu : r = .close
    · subst r
      exact True.intro
    have enc : ctx.scriptContextRedeemer = spendRedeemerData r :=
      Common.spendRedeemerOfData_eq hr
    have hc : ∃ tag fields, raw = some (.Constr tag fields) := by
      cases raw with
      | none => exact False.elim (reject_missing_update_datum hu hsi enc ha)
      | some d =>
        apply Classical.byContradiction
        intro h
        exact reject_nonconstructor_update_datum hu hsi enc
          (fun tag fields e => h ⟨tag, fields, congrArg some e⟩) ha
    obtain ⟨tag, fields, rfl⟩ := hc
    cases r with
    | propose i =>
      cases fields with
      | nil => exact False.elim (reject_empty_update_datum hu hsi enc ha)
      | cons c tail => exact ⟨tag, c, tail, rfl⟩
    | apply i => exact ⟨tag, fields, rfl, apply_requires_payloads hsi hr ha⟩
    | close => exact False.elim (hu rfl)

/-- The model decodes the entire datum. Its accepted spends therefore meet
the same minimum requirements, for any choice of model parameters. -/
theorem model_spend_fields {p : Params} {ctx : ScriptContext} {ref : TxOutRef} {raw : Option Datum}
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref raw)
    (ha : specAccepts p ctx = true) :
    ∃ r, spendRedeemerOf ctx = some r ∧ RequiredFields r raw := by
  cases hown : ownInputOf ctx with
  | none => simp [specAccepts, hsi, specSpend, hown] at ha
  | some own =>
    obtain ⟨d, r, hd, hr, _⟩ := Common.spend_parts hown ha
    have enc : raw = some (datumData d) := by
      cases raw with
      | none => simp [spendDatumOf, hsi] at hd
      | some data =>
        exact congrArg some (Common.datumOfData_eq (by simpa [spendDatumOf, hsi] using hd))
    refine ⟨r, hr, ?_⟩
    rw [enc]
    cases r with
    | close => exact True.intro
    | propose _ => exact ⟨0, d.current, _, rfl⟩
    | apply _ =>
      obtain ⟨n, t, hn, ht⟩ := Properties.Apply.apply_requires_pending hown hd hr ha
      refine ⟨0, _, rfl, d.current, n, t, [], [], [], ?_⟩
      simp [hn, ht, optionData]

/-- The model and handler agree on rejection whenever a required field or
decodable redeemer is missing. No converse is claimed for readable data. -/
theorem missing_fields_agree {ctx : ScriptContext} {ref : TxOutRef} {raw : Option Datum}
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref raw)
    (hbad : ¬ ∃ r, spendRedeemerOf ctx = some r ∧ RequiredFields r raw) :
    TxBuilder.Agrees spendValidator ctx :=
  ⟨fun ha => False.elim (hbad (accepted_spend_fields hsi ha)),
   fun ha => False.elim (hbad (model_spend_fields hsi ha))⟩

end Formal.Settings.Agreement.UpdateDatum
