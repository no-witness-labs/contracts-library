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
open CardanoLedgerApi.V3
open Formal.Settings.Spec
open Formal.Settings.Common

variable {p : Params} {ctx : ScriptContext} {own : TxOut} {d : SettingsDatum} {outIx : Int}

/-! ## Reading the check -/

/-- An accepted propose has a time `now` and passes `proposeOk`. -/
theorem propose_parts (hown : ownInputOf ctx = some own) (hd : spendDatumOf ctx = some d)
    (hr : spendRedeemerOf ctx = some (.propose outIx)) (h : specAccepts p ctx = true) :
    ∃ now, nowOf ctx.scriptContextTxInfo = some now ∧
      proposeOk p d own ctx.scriptContextTxInfo now outIx = true := by
  obtain ⟨d', r, hd', hr', hok⟩ := spend_parts hown h
  rw [hd] at hd'; cases hd'
  rw [hr] at hr'; cases hr'
  cases hnow : nowOf ctx.scriptContextTxInfo with
  | none => simp [spendOk, hnow] at hok
  | some now => exact ⟨now, rfl, by simpa [spendOk, hnow] using hok⟩

/-- The parts of `proposeOk`. -/
theorem proposeOk_eq_true {info : TxInfo} {now : Int}
    (h : proposeOk p d own info now outIx = true) :
    authorized p.proposeAuth info = true ∧
    ∃ raw next, continuationDatum p own info outIx = some raw ∧
      datumOfData raw = some ⟨d.current, some next, some (now + p.applyDelay)⟩ ∧
      p.validateDatum next = true ∧ next ≠ d.current := by
  unfold proposeOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨ha, hrest⟩ := h
  refine ⟨ha, ?_⟩
  cases hc : continuationDatum p own info outIx with
  | none => simp [hc] at hrest
  | some raw =>
    cases hdd : datumOfData raw with
    | none => simp [hc, hdd] at hrest
    | some dd =>
      rcases dd with ⟨c, _ | next, _ | t⟩
      · simp [hc, hdd] at hrest
      · simp [hc, hdd] at hrest
      · simp [hc, hdd] at hrest
      · simp only [hc, hdd, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hrest
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hrest
        subst h1
        subst h2
        exact ⟨raw, next, rfl, hdd, h3, h4⟩

/-! ## Must-reject (`spec.md` §6.d) -/

/-- P1, R1, I1, SET-006: an accepted propose has the proposer's authorization. -/
theorem propose_requires_authorization (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (h : specAccepts p ctx = true) :
    AuthorizedBy p.proposeAuth ctx.scriptContextTxInfo := by
  obtain ⟨_, _, hok⟩ := propose_parts hown hd hr h
  exact (authorized_iff _ _).mp (proposeOk_eq_true hok).1

/-- P0: an accepted propose has a finite validity lower bound. -/
theorem propose_requires_time (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (h : specAccepts p ctx = true) :
    ∃ now, nowOf ctx.scriptContextTxInfo = some now := by
  obtain ⟨now, hnow, _⟩ := propose_parts hown hd hr h
  exact ⟨now, hnow⟩

/-- P3, I3, SET-009: the continuation at `out_ix` of an accepted propose has the full
address of the spent UTxO (staking part too), an inline datum and no reference
script. It holds only the NFT and ADA. -/
theorem propose_requires_continuation (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (h : specAccepts p ctx = true) :
    ∃ o raw sh, outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o ∧
      o.txOutAddress = own.txOutAddress ∧
      o.txOutDatum = .OutputDatum raw ∧ o.txOutReferenceScript = none ∧
      scriptHashOf own = some sh ∧ holdsOnlyNft sh p.tokenName o.txOutValue = true := by
  obtain ⟨_, _, hok⟩ := propose_parts hown hd hr h
  obtain ⟨_, _, _, hc, _⟩ := proposeOk_eq_true hok
  obtain ⟨sh, o, hsh, ho, haddr, hod, hor, hnft⟩ := continuationDatum_eq_some hc
  exact ⟨o, _, sh, ho, haddr, hod, hor, hsh, hnft⟩

/-- P4, I6, I7, SET-005: the continuation at `out_ix` of an accepted propose has the
datum `(current, Some next, Some (now + apply_delay))`. It keeps `current`, and the
new value `next` is valid and different from `current`. -/
theorem propose_writes_pending (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (h : specAccepts p ctx = true) :
    ∃ now next o, nowOf ctx.scriptContextTxInfo = some now ∧
      outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o ∧
      o.txOutDatum =
        .OutputDatum (datumData ⟨d.current, some next, some (now + p.applyDelay)⟩) ∧
      p.validateDatum next = true ∧ next ≠ d.current := by
  obtain ⟨now, hnow, hok⟩ := propose_parts hown hd hr h
  obtain ⟨_, raw, next, hc, hdd, hv, hne⟩ := proposeOk_eq_true hok
  obtain ⟨_, o, _, ho, _, hod, _, _⟩ := continuationDatum_eq_some hc
  refine ⟨now, next, o, hnow, ho, ?_, hv, hne⟩
  rw [hod, datumOfData_eq hdd]

/-- R1: a propose without the proposer's authorization is rejected. -/
theorem reject_propose_unauthorized (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (ha : ¬ AuthorizedBy p.proposeAuth ctx.scriptContextTxInfo) :
    specAccepts p ctx = false :=
  Bool.eq_false_iff.mpr fun h => ha (propose_requires_authorization hown hd hr h)

/-- P0: a propose without a finite validity lower bound is rejected. -/
theorem reject_propose_no_time (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (hn : nowOf ctx.scriptContextTxInfo = none) :
    specAccepts p ctx = false :=
  Bool.eq_false_iff.mpr fun h => by
    obtain ⟨now, hnow⟩ := propose_requires_time hown hd hr h
    rw [hn] at hnow; cases hnow

/-- R5: a propose whose continuation datum is not
`(current, Some next, Some (now + apply_delay))` for any `next` is rejected. -/
theorem reject_propose_tampered {now : Int} (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (hnow : nowOf ctx.scriptContextTxInfo = some now)
    (ht : ∀ o, outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o → ∀ next,
      o.txOutDatum ≠
        .OutputDatum (datumData ⟨d.current, some next, some (now + p.applyDelay)⟩)) :
    specAccepts p ctx = false :=
  Bool.eq_false_iff.mpr fun h => by
    obtain ⟨now', next, o, hnow', ho, hod, _, _⟩ := propose_writes_pending hown hd hr h
    rw [hnow] at hnow'; cases hnow'
    exact ht o ho next hod

/-- R6, I6: a propose of the current value is rejected. -/
theorem reject_propose_noop {o : TxOut} {t : Option Int} (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (ho : outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o)
    (hod : o.txOutDatum = .OutputDatum (datumData ⟨d.current, some d.current, t⟩)) :
    specAccepts p ctx = false :=
  Bool.eq_false_iff.mpr fun h => by
    obtain ⟨_, next, o', _, ho', hod', _, hne⟩ := propose_writes_pending hown hd hr h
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
    obtain ⟨_, next', o', _, ho', hod', hv', _⟩ := propose_writes_pending hown hd hr h
    rw [ho] at ho'; cases ho'
    rw [hod] at hod'
    injection hod' with hod'
    injection (datumData_inj hod') with _ hnext _
    injection hnext with hnext
    rw [← hnext, hv] at hv'
    cases hv'

/-! ## Must-accept (`spec.md` §6.c) -/

/-- P0–P4: a propose is accepted when the proposer has authorized it, the validity
lower bound `now` is finite, and the continuation at `out_ix` has the address of the
spent UTxO, only the NFT and ADA, no reference script, and the inline datum
`(current, Some next, Some (now + apply_delay))`, where `next` is valid and different
from `current`. The pending pair of the spent datum can be anything. -/
theorem propose_accepts {now : Int} {next : Data} {sh : ScriptHash} {o : TxOut}
    (hown : ownInputOf ctx = some own)
    (hd : spendDatumOf ctx = some d) (hr : spendRedeemerOf ctx = some (.propose outIx))
    (ha : AuthorizedBy p.proposeAuth ctx.scriptContextTxInfo)
    (hnow : nowOf ctx.scriptContextTxInfo = some now)
    (hsh : scriptHashOf own = some sh)
    (ho : outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o)
    (haddr : o.txOutAddress = own.txOutAddress)
    (hnft : holdsOnlyNft sh p.tokenName o.txOutValue = true)
    (hor : o.txOutReferenceScript = none)
    (hod : o.txOutDatum =
      .OutputDatum (datumData ⟨d.current, some next, some (now + p.applyDelay)⟩))
    (hv : p.validateDatum next = true) (hne : next ≠ d.current) :
    specAccepts p ctx = true := by
  apply spend_accepts hown hd hr
  simp [spendOk, proposeOk, continuationDatum, settingsOutputDatum,
    (authorized_iff _ _).mpr ha, hnow, hsh, ho, haddr, hnft, hor, hod,
    datumOfData_datumData, hv, hne]

end Formal.Settings.Propose
