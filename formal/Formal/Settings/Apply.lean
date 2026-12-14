import CardanoLedgerApi.V3
import Formal.Settings.Spec
import Formal.Settings.Common

/-!
# Settings: Apply

Theorems on the spec for the `Apply` redeemer of the spend endpoint (`spec.md` §5.c).
Plain Lean, no Blaster, true for every script context.

Each theorem has the same three hypotheses: the script spends the UTxO `own`, which
is among the inputs (`hown`), the datum decodes to `d` (`hd`), and the redeemer
decodes to `Apply { out_ix }` (`hr`).
-/

namespace Formal.Settings.Apply

open PlutusCore.Data (Data)
open CardanoLedgerApi.V1.Value (withoutLovelace lovelaceOf)
open CardanoLedgerApi.V3
open Formal.Settings.Spec
open Formal.Settings.Common

variable {p : Params} {ctx : ScriptContext} {own : TxOut} {d : SettingsDatum} {outIx : Int}

/-! ## Reading the check -/

/-- An accepted apply has a time `now` and passes `applyOk`. -/
theorem apply_parts (hown : ownInputOf ctx = some own) (hd : spendDatumOf ctx = some d)
    (hr : spendRedeemerOf ctx = some (.apply outIx)) (h : specAccepts p ctx = true) :
    ∃ now, nowOf ctx.scriptContextTxInfo = some now ∧
      applyOk p d own ctx.scriptContextTxInfo now outIx = true := by
  obtain ⟨d', r, hd', hr', hok⟩ := spend_parts hown h
  rw [hd] at hd'; cases hd'
  rw [hr] at hr'; cases hr'
  cases hnow : nowOf ctx.scriptContextTxInfo with
  | none => simp [spendOk, hnow] at hok
  | some now => exact ⟨now, rfl, by simpa [spendOk, hnow] using hok⟩

/-- The parts of `applyOk`. -/
theorem applyOk_eq_true {info : TxInfo} {now : Int}
    (h : applyOk p d own info now outIx = true) :
    authorized p.applyAuth info = true ∧
    ∃ next t, d.next = some next ∧ d.nextApply = some t ∧ t ≤ now ∧
      p.validateDatum next = true ∧
      continuationDatum own info outIx = some (datumData ⟨next, none, none⟩) := by
  unfold applyOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨ha, hrest⟩ := h
  refine ⟨ha, ?_⟩
  rcases d with ⟨cur, _ | next, _ | t⟩
  · simp at hrest
  · simp at hrest
  · simp at hrest
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
    obtain ⟨⟨h1, h2⟩, h3⟩ := hrest
    exact ⟨next, t, rfl, rfl, h1, h2, h3⟩

/-! ## Must-reject (`spec.md` §6.d) -/

/-- A1, R2, SET-006: an accepted apply has the applier's authorization. -/
theorem apply_requires_authorization (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.apply outIx))
    (h : specAccepts p ctx = true) :
    AuthorizedBy p.applyAuth ctx.scriptContextTxInfo := by
  obtain ⟨_, _, hok⟩ := apply_parts hown hd hr h
  exact (authorized_iff _ _).mp (applyOk_eq_true hok).1

/-- A0: an accepted apply has a finite validity lower bound. -/
theorem apply_requires_time (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.apply outIx))
    (h : specAccepts p ctx = true) :
    ∃ now, nowOf ctx.scriptContextTxInfo = some now := by
  obtain ⟨now, hnow, _⟩ := apply_parts hown hd hr h
  exact ⟨now, hnow⟩

/-- A2, R4, I5: an accepted apply spends a datum with a pending pair. -/
theorem apply_requires_pending (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.apply outIx))
    (h : specAccepts p ctx = true) :
    ∃ next t, d.next = some next ∧ d.nextApply = some t := by
  obtain ⟨_, _, hok⟩ := apply_parts hown hd hr h
  obtain ⟨_, next, t, hn, ht, _⟩ := applyOk_eq_true hok
  exact ⟨next, t, hn, ht⟩

/-- A3, R3, I4, SET-001: an accepted apply has a pending deadline `t` and a finite
validity lower bound `now`, with `t ≤ now`. -/
theorem apply_requires_deadline (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.apply outIx))
    (h : specAccepts p ctx = true) :
    ∃ t now, d.nextApply = some t ∧ nowOf ctx.scriptContextTxInfo = some now ∧ t ≤ now := by
  obtain ⟨now, hnow, hok⟩ := apply_parts hown hd hr h
  obtain ⟨_, _, t, _, ht, hle, _⟩ := applyOk_eq_true hok
  exact ⟨t, now, ht, hnow, hle⟩

/-- A4, I3, SET-003, SET-009: the continuation at `out_ix` of an accepted apply has the full
address of the spent UTxO (staking part too), an inline datum and no reference
script. It preserves the non-ADA assets and at least the input lovelace. -/
theorem apply_requires_continuation (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.apply outIx))
    (h : specAccepts p ctx = true) :
    ∃ o raw, outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o ∧
      o.txOutAddress = own.txOutAddress ∧
      o.txOutDatum = .OutputDatum raw ∧ o.txOutReferenceScript = none ∧
      withoutLovelace o.txOutValue = withoutLovelace own.txOutValue ∧
      lovelaceOf own.txOutValue ≤ lovelaceOf o.txOutValue := by
  obtain ⟨_, _, hok⟩ := apply_parts hown hd hr h
  obtain ⟨_, _, _, _, _, _, _, hc⟩ := applyOk_eq_true hok
  obtain ⟨o, ho, hcont⟩ := continuationDatum_eq_some hc
  exact ⟨o, _, ho, hcont⟩

/-- A5, I7, SET-002: the continuation at `out_ix` of an accepted apply has the datum
`(next, None, None)`, where `next` is the pending value of the spent datum, and
`next` is valid. -/
theorem apply_promotes_next (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.apply outIx))
    (h : specAccepts p ctx = true) :
    ∃ next o, d.next = some next ∧
      outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o ∧
      o.txOutDatum = .OutputDatum (datumData ⟨next, none, none⟩) ∧
      p.validateDatum next = true := by
  obtain ⟨_, _, hok⟩ := apply_parts hown hd hr h
  obtain ⟨_, next, _, hn, _, _, hv, hc⟩ := applyOk_eq_true hok
  obtain ⟨o, ho, _, hod, _⟩ := continuationDatum_eq_some hc
  exact ⟨next, o, hn, ho, hod, hv⟩

/-- R2: an apply without the applier's authorization is rejected. -/
theorem reject_apply_unauthorized (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.apply outIx))
    (ha : ¬ AuthorizedBy p.applyAuth ctx.scriptContextTxInfo) :
    specAccepts p ctx = false :=
  Bool.eq_false_iff.mpr fun h => ha (apply_requires_authorization hown hd hr h)

/-- R3: an apply without a finite validity lower bound is rejected. -/
theorem reject_apply_no_time (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.apply outIx))
    (hn : nowOf ctx.scriptContextTxInfo = none) :
    specAccepts p ctx = false :=
  Bool.eq_false_iff.mpr fun h => by
    obtain ⟨now, hnow⟩ := apply_requires_time hown hd hr h
    rw [hn] at hnow; cases hnow

/-- R4: an apply of a datum without a pending pair is rejected. -/
theorem reject_apply_no_pending (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.apply outIx))
    (hn : d.next = none ∨ d.nextApply = none) :
    specAccepts p ctx = false :=
  Bool.eq_false_iff.mpr fun h => by
    obtain ⟨next, t, h1, h2⟩ := apply_requires_pending hown hd hr h
    rcases hn with hn | hn
    · rw [hn] at h1; cases h1
    · rw [hn] at h2; cases h2

/-- R3, SET-001: an apply before the pending deadline is rejected. -/
theorem reject_apply_premature {t now : Int} (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.apply outIx))
    (ht : d.nextApply = some t) (hnow : nowOf ctx.scriptContextTxInfo = some now)
    (hlt : now < t) :
    specAccepts p ctx = false :=
  Bool.eq_false_iff.mpr fun h => by
    obtain ⟨t', now', ht', hnow', hle⟩ := apply_requires_deadline hown hd hr h
    rw [ht] at ht'; cases ht'
    rw [hnow] at hnow'; cases hnow'
    exact absurd hle (Int.not_le.mpr hlt)

/-- R5: an apply whose continuation datum is not `(next, None, None)` is rejected. -/
theorem reject_apply_tampered {next : Data} (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.apply outIx))
    (hn : d.next = some next)
    (ht : ∀ o, outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o →
      o.txOutDatum ≠ .OutputDatum (datumData ⟨next, none, none⟩)) :
    specAccepts p ctx = false :=
  Bool.eq_false_iff.mpr fun h => by
    obtain ⟨next', o, hn', ho, hod, _⟩ := apply_promotes_next hown hd hr h
    rw [hn] at hn'; cases hn'
    exact ht o ho hod

/-- R7: an apply of a pending value that `validateDatum` refuses is rejected. -/
theorem reject_apply_invalid_value {next : Data} (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.apply outIx))
    (hn : d.next = some next) (hv : p.validateDatum next = false) :
    specAccepts p ctx = false :=
  Bool.eq_false_iff.mpr fun h => by
    obtain ⟨next', _, hn', _, _, hv'⟩ := apply_promotes_next hown hd hr h
    rw [hn] at hn'; cases hn'
    rw [hv] at hv'; cases hv'

/-! ## Must-accept (`spec.md` §6.c) -/

/-- A0–A5: an apply is accepted when the applier has authorized it, the datum has a
pending pair `(next, t)` with a valid `next`, the validity lower bound `now` is at
or after `t`, and the continuation at `out_ix` has the address of the spent UTxO,
the same non-ADA assets, at least its lovelace, no reference script, and the inline datum
`(next, None, None)`. -/
theorem apply_accepts {next : Data} {t now : Int} {o : TxOut}
    (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.apply outIx))
    (ha : AuthorizedBy p.applyAuth ctx.scriptContextTxInfo)
    (hn : d.next = some next) (ht : d.nextApply = some t) (hv : p.validateDatum next = true)
    (hnow : nowOf ctx.scriptContextTxInfo = some now) (hle : t ≤ now)
    (ho : outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o)
    (haddr : o.txOutAddress = own.txOutAddress)
    (hassets : withoutLovelace o.txOutValue = withoutLovelace own.txOutValue)
    (hada : lovelaceOf own.txOutValue ≤ lovelaceOf o.txOutValue)
    (hor : o.txOutReferenceScript = none)
    (hod : o.txOutDatum = .OutputDatum (datumData ⟨next, none, none⟩)) :
    specAccepts p ctx = true := by
  apply spend_accepts hown hd hr
  simp [spendOk, applyOk, continuationDatum,
    (authorized_iff _ _).mpr ha, hnow, hn, ht, hle, hv, ho, haddr, hassets, hada, hor, hod]

end Formal.Settings.Apply
