import CardanoLedgerApi.V3
import Formal.Settings.Spec
import Formal.Settings.Common

/-!
# Settings: Propose

Theorems on the spec for the `Propose` redeemer of the spend endpoint (`spec.md` §5.b).
Plain Lean, no Blaster, true for every script context.

Each theorem has the same three hypotheses: the script spends the UTxO `own`, which
is among the inputs (`hown`), the datum decodes to `d` (`hd`), and the redeemer
decodes to `Propose { out_ix }` (`hr`).

The pending pair of `d` is not read: a new proposal replaces it (§5.b).
-/

namespace Formal.Settings.Propose

open PlutusCore.Data (Data)
open CardanoLedgerApi.V1.Value (withoutLovelace lovelaceOf)
open CardanoLedgerApi.V3
open Formal.Settings.Spec
open Formal.Settings.Common

variable {p : Params} {ctx : ScriptContext} {own : TxOut} {d : SettingsDatum} {outIx : Int}

/-! ## Reading the check -/

/-- An accepted propose has a finite upper bound `upper` and passes `proposeOk`. -/
theorem propose_parts (hown : ownInputOf ctx = some own) (hd : spendDatumOf ctx = some d)
    (hr : spendRedeemerOf ctx = some (.propose outIx)) (h : specAccepts p ctx = true) :
    ∃ upper, upperOf ctx.scriptContextTxInfo = some upper ∧
      proposeOk p d own ctx.scriptContextTxInfo upper outIx = true := by
  obtain ⟨d', r, hd', hr', hok⟩ := spend_parts hown h
  rw [hd] at hd'; cases hd'
  rw [hr] at hr'; cases hr'
  cases hupper : upperOf ctx.scriptContextTxInfo with
  | none => simp [spendOk, hupper] at hok
  | some upper => exact ⟨upper, rfl, by simpa [spendOk, hupper] using hok⟩

/-- The parts of `proposeOk`. -/
theorem proposeOk_eq_true {info : TxInfo} {upper : Int}
    (h : proposeOk p d own info upper outIx = true) :
    authorized p.proposeAuth info = true ∧
    ∃ raw next t, continuationDatum own info outIx = some raw ∧
      datumOfData raw = some ⟨d.current, some next, some t⟩ ∧
      upper + p.applyDelay ≤ t ∧
      p.validateDatum next = true ∧ next ≠ d.current := by
  unfold proposeOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨ha, hrest⟩ := h
  refine ⟨ha, ?_⟩
  cases hc : continuationDatum own info outIx with
  | none => simp [hc] at hrest
  | some raw =>
    cases hdd : datumOfData raw with
    | none => simp [hc, hdd] at hrest
    | some dd =>
      rcases dd with ⟨c, _ | next, _ | t⟩
      · simp [hc, hdd] at hrest
      · simp [hc, hdd] at hrest
      · simp [hc, hdd] at hrest
      · simp only [hc, hdd, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
          decide_eq_true_eq] at hrest
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hrest
        subst h1
        exact ⟨raw, next, t, rfl, hdd, h2, h3, h4⟩

/-! ## Must-reject (`spec.md` §6.d) -/

/-- P1, R1, I1, SET-006: an accepted propose has the proposer's authorization. -/
theorem propose_requires_authorization (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (h : specAccepts p ctx = true) :
    AuthorizedBy p.proposeAuth ctx.scriptContextTxInfo := by
  obtain ⟨_, _, hok⟩ := propose_parts hown hd hr h
  exact (authorized_iff _ _).mp (proposeOk_eq_true hok).1

/-- P0: an accepted propose has a finite validity upper bound. -/
theorem propose_requires_time (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (h : specAccepts p ctx = true) :
    ∃ upper, upperOf ctx.scriptContextTxInfo = some upper := by
  obtain ⟨upper, hupper, _⟩ := propose_parts hown hd hr h
  exact ⟨upper, hupper⟩

/-- P3, I3, I9, SET-003, SET-009. The continuation keeps the full address and
non-ADA value, carries at least the spent lovelace, and has an inline datum
and no reference script. -/
theorem propose_requires_continuation (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (h : specAccepts p ctx = true) :
    ∃ o raw, outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o ∧
      o.txOutAddress = own.txOutAddress ∧
      o.txOutDatum = .OutputDatum raw ∧ o.txOutReferenceScript = none ∧
      withoutLovelace o.txOutValue = withoutLovelace own.txOutValue ∧
      lovelaceOf own.txOutValue ≤ lovelaceOf o.txOutValue := by
  obtain ⟨_, _, hok⟩ := propose_parts hown hd hr h
  obtain ⟨_, raw, _, _, hc, _⟩ := proposeOk_eq_true hok
  obtain ⟨o, ho⟩ := continuationDatum_eq_some hc
  exact ⟨o, raw, ho⟩

/-- P4, I6, I7, SET-004, SET-005. Propose keeps `current` and writes a valid,
different `next`. The deadline is at least `upper + apply_delay`. -/
theorem propose_writes_pending (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (h : specAccepts p ctx = true) :
    ∃ upper next t o, upperOf ctx.scriptContextTxInfo = some upper ∧
      outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o ∧
      o.txOutDatum = .OutputDatum (datumData ⟨d.current, some next, some t⟩) ∧
      upper + p.applyDelay ≤ t ∧ p.validateDatum next = true ∧ next ≠ d.current := by
  obtain ⟨upper, hupper, hok⟩ := propose_parts hown hd hr h
  obtain ⟨_, raw, next, t, hc, hdd, hdelay, hv, hne⟩ := proposeOk_eq_true hok
  obtain ⟨o, ho, _, hod, _⟩ := continuationDatum_eq_some hc
  refine ⟨upper, next, t, o, hupper, ho, ?_, hdelay, hv, hne⟩
  rw [hod, datumOfData_eq hdd]

/-- R1: a propose without the proposer's authorization is rejected. -/
theorem reject_propose_unauthorized (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (ha : ¬ AuthorizedBy p.proposeAuth ctx.scriptContextTxInfo) :
    specAccepts p ctx = false :=
  Bool.eq_false_iff.mpr fun h => ha (propose_requires_authorization hown hd hr h)

/-- P0: a propose without a finite validity upper bound is rejected. -/
theorem reject_propose_no_time (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (hn : upperOf ctx.scriptContextTxInfo = none) :
    specAccepts p ctx = false :=
  Bool.eq_false_iff.mpr fun h => by
    obtain ⟨upper, hupper⟩ := propose_requires_time hown hd hr h
    rw [hn] at hupper; cases hupper

/-- R5. A proposal fails if the selected inline datum cannot preserve `current`
and contain a complete pending pair with a sufficiently late deadline. -/
theorem reject_propose_tampered {upper : Int} (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (hupper : upperOf ctx.scriptContextTxInfo = some upper)
    (ht : ∀ o, outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o →
      ∀ next t, upper + p.applyDelay ≤ t →
        o.txOutDatum ≠ .OutputDatum (datumData ⟨d.current, some next, some t⟩)) :
    specAccepts p ctx = false :=
  Bool.eq_false_iff.mpr fun h => by
    obtain ⟨upper', next, t, o, hupper', ho, hod, hdelay, _⟩ := propose_writes_pending hown hd hr h
    rw [hupper] at hupper'; cases hupper'
    exact ht o ho next t hdelay hod

/-- R6, I6: a propose of the current value is rejected. -/
theorem reject_propose_noop {o : TxOut} {t : Option Int} (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (ho : outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o)
    (hod : o.txOutDatum = .OutputDatum (datumData ⟨d.current, some d.current, t⟩)) :
    specAccepts p ctx = false :=
  Bool.eq_false_iff.mpr fun h => by
    obtain ⟨_, next, _, o', _, ho', hod', _, _, hne⟩ := propose_writes_pending hown hd hr h
    rw [ho] at ho'; cases ho'
    rw [hod] at hod'
    injection hod' with hod'
    injection (datumData_inj hod') with _ hnext _
    injection hnext with hnext
    exact hne hnext.symm

/-- R7: a propose of a value that `validateDatum` refuses is rejected. -/
theorem reject_propose_invalid_value {o : TxOut} {c next : Data} {t : Option Int}
    (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (ho : outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o)
    (hod : o.txOutDatum = .OutputDatum (datumData ⟨c, some next, t⟩))
    (hv : p.validateDatum next = false) :
    specAccepts p ctx = false :=
  Bool.eq_false_iff.mpr fun h => by
    obtain ⟨_, next', _, o', _, ho', hod', _, hv', _⟩ := propose_writes_pending hown hd hr h
    rw [ho] at ho'; cases ho'
    rw [hod] at hod'
    injection hod' with hod'
    injection (datumData_inj hod') with _ hnext _
    injection hnext with hnext
    rw [← hnext, hv] at hv'
    cases hv'

/-! ## Must-accept (`spec.md` §6.c) -/

/-- P0–P4. An authorized proposer may set any deadline at or after the delay
floor. The continuation preserves the active setting, address and non-ADA value,
carries at least the spent lovelace and stages a valid change. -/
theorem propose_accepts {upper t : Int} {next : Data} {o : TxOut}
    (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (ha : AuthorizedBy p.proposeAuth ctx.scriptContextTxInfo)
    (hupper : upperOf ctx.scriptContextTxInfo = some upper) (hdelay : upper + p.applyDelay ≤ t)
    (ho : outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o)
    (haddr : o.txOutAddress = own.txOutAddress)
    (hassets : withoutLovelace o.txOutValue = withoutLovelace own.txOutValue)
    (hada : lovelaceOf own.txOutValue ≤ lovelaceOf o.txOutValue)
    (hor : o.txOutReferenceScript = none)
    (hod : o.txOutDatum = .OutputDatum (datumData ⟨d.current, some next, some t⟩))
    (hv : p.validateDatum next = true) (hne : next ≠ d.current) :
    specAccepts p ctx = true := by
  apply spend_accepts hown hd hr
  simp [spendOk, proposeOk, continuationDatum, (authorized_iff _ _).mpr ha,
    hupper, ho, haddr, hassets, hada, hor, hod, datumOfData_datumData, hdelay, hv, hne]

end Formal.Settings.Propose
