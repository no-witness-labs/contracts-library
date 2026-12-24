import Formal.Settings.Properties.MultiTx
import Formal.Settings.Properties.Close

/-!
# Settings lifecycle and spend decoding

These are theorems about `specAccepts`. The ledger premises for SET-018 are
explicit. No theorem in this module assumes agreement with the compiled script.
-/

namespace Formal.Settings.Properties.Security

open CardanoLedgerApi.V3
open Formal.Settings.Spec
open Formal.Settings.Common
open Formal.Settings.Properties.MultiTx

variable {p : Params}

/-- SET-020. The rejection rule also covers an unresolved spending input.
The spend purpose matters because minting uses a different decoder. -/
theorem reject_malformed_spend {ctx : ScriptContext} {ref : TxOutRef} {raw : Option Datum}
    (hsp : ctx.scriptContextScriptInfo = .SpendingScript ref raw)
    (hbad : spendDatumOf ctx = none ∨ spendRedeemerOf ctx = none) :
    specAccepts p ctx = false := by
  cases hown : ownInputOf ctx with
  | none =>
    simp only [specAccepts, hsp]
    simp [specSpend, hown]
  | some own =>
    rcases hbad with hd | hr
    · exact reject_spend_bad_datum hown hd
    · exact reject_spend_bad_redeemer hown hr

/-- SET-019. Every selected launch or continuation output has a pending
pair or neither field. The output need never be spent by a later step. -/
theorem live_output_wellformed {o : TxOut}
    (hout : (∃ l : Launch, l.Accepted p ∧
      outputAt l.ctx.scriptContextTxInfo.txInfoOutputs l.outIx = some o) ∨
      (∃ s : Step, s.Accepted p ∧ s.cont = some o)) :
    ∃ d : SettingsDatum, o.txOutDatum = .OutputDatum (datumData d) ∧ WellFormed d := by
  rcases hout with ⟨l, hl, ho⟩ | ⟨s, hs, hc⟩
  · obtain ⟨_, c, he, _, _, _, hd, _⟩ := Mint.mint_requires_output hl.2.1 hl.2.2 hl.1
    rw [ho] at he
    cases he
    exact ⟨⟨c, none, none⟩, hd, rfl⟩
  · obtain ⟨ha, hw, hd, hr⟩ := hs
    cases hri : s.r with
    | propose i =>
      rw [hri] at hr
      simp only [Step.cont, hri] at hc
      obtain ⟨_, n, t, _, _, he, hdat, _⟩ := Propose.propose_writes_pending hw hd hr ha
      rw [hc] at he
      cases he
      exact ⟨⟨s.d.current, some n, some t⟩, hdat, rfl⟩
    | apply i =>
      rw [hri] at hr
      simp only [Step.cont, hri] at hc
      obtain ⟨n, _, _, he, hdat, _⟩ := Apply.apply_promotes_next hw hd hr ha
      rw [hc] at he
      cases he
      exact ⟨⟨n, none, none⟩, hdat, rfl⟩
    | close => simp [Step.cont, hri] at hc

/-- An accepted spend without any output preserving its non-ADA value
can only be a Close. Both update redeemers require such an output. -/
private theorem close_of_no_continuation {ctx : ScriptContext} {own : TxOut}
    (hw : ownInputOf ctx = some own) (ha : specAccepts p ctx = true)
    (hno : ∀ o ∈ ctx.scriptContextTxInfo.txInfoOutputs,
      withoutLovelace o.txOutValue ≠ withoutLovelace own.txOutValue) :
    spendRedeemerOf ctx = some .close := by
  have impossible {i : Int} {o : TxOut}
      (ho : outputAt ctx.scriptContextTxInfo.txInfoOutputs i = some o)
      (he : withoutLovelace o.txOutValue = withoutLovelace own.txOutValue) : False := by
    unfold outputAt at ho
    split at ho
    · contradiction
    · exact hno o (List.mem_of_getElem? ho) he
  obtain ⟨d, r, hd, hr, _⟩ := spend_parts hw ha
  cases r with
  | propose i =>
    obtain ⟨_, _, ho, _, _, _, he, _⟩ := Propose.propose_requires_continuation hw hd hr ha
    exact False.elim (impossible ho he)
  | apply i =>
    obtain ⟨_, _, ho, _, _, _, he, _⟩ := Apply.apply_requires_continuation hw hd hr ha
    exact False.elim (impossible ho he)
  | close => exact hr

private theorem burn_balance {inputs outputs : Nat} {delta : Int}
    (hburn : delta < 0) (hcap : inputs ≤ 1)
    (hbalance : (outputs : Int) = (inputs : Int) + delta) :
    0 < inputs ∧ outputs = 0 := by omega

/-- SET-018. A net burn of the configured NFT forces an authorized Close of
the live reference in the same transaction. Assume unique custody from the
instance history and conservation of the NFT. Each input at this script must
pass the model with its actual spending redeemer. Quantities in canonical
inputs and outputs are nonnegative. The burn forces the live input to be
present and determines its redeemer. -/
theorem burn_requires_authorized_close {policy : CurrencySymbol} {live : TxOutRef}
    {info : TxInfo} (hburn : (valueOf policy p.tokenName info.txInfoMint : Int) < 0)
    (hvalid : ∀ i ∈ info.txInfoInputs,
      i.txInInfoResolved.txOutAddress.addressCredential = .ScriptCredential policy →
      ∃ (raw : Option Datum) (r : Redeemer),
        findRedeemer (.Spending i.txInInfoOutRef) info.txInfoRedeemers = some r ∧
        let ctx : ScriptContext := ⟨info, r, .SpendingScript i.txInInfoOutRef raw⟩
        ownInputOf ctx = some i.txInInfoResolved ∧ specAccepts p ctx = true) :
    let units := fun o : TxOut => (valueOf policy p.tokenName (withoutLovelace o.txOutValue)).toNat
    let inputs := (info.txInfoInputs.map (fun i => units i.txInInfoResolved)).sum
    let outputs := (info.txInfoOutputs.map units).sum
    inputs ≤ 1 →
    (outputs : Int) = (inputs : Int) + valueOf policy p.tokenName info.txInfoMint →
    (∀ i ∈ info.txInfoInputs, 0 < units i.txInInfoResolved →
      i.txInInfoOutRef = live ∧
      i.txInInfoResolved.txOutAddress.addressCredential = .ScriptCredential policy) →
    (∃ i ∈ info.txInfoInputs, i.txInInfoOutRef = live ∧ 0 < units i.txInInfoResolved) ∧
    (findRedeemer (.Spending live) info.txInfoRedeemers).bind spendRedeemerOfData = some .close ∧
    AuthorizedBy p.applyAuth info := by
  intro units inputs outputs hcap hbalance hcustody
  obtain ⟨hin, hout⟩ := burn_balance hburn hcap hbalance
  obtain ⟨q, hq, hpos⟩ := Nat.sum_pos_iff_exists_pos.mp hin
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  obtain ⟨href, haddr⟩ := hcustody i hi hpos
  obtain ⟨raw, r, hlookup, hw, ha⟩ := hvalid i hi haddr
  have hr := close_of_no_continuation hw ha (by
    change ∀ o ∈ info.txInfoOutputs, withoutLovelace o.txOutValue ≠ _
    intro o ho he
    have hsame : units o = units i.txInInfoResolved := by simp only [units, he]
    have hpositive : 0 < outputs := Nat.sum_pos_iff_exists_pos.mpr
      ⟨units o, List.mem_map.mpr ⟨o, ho, rfl⟩, hsame.symm ▸ hpos⟩
    exact (Nat.ne_of_gt hpositive) hout)
  refine ⟨⟨i, hi, href, hpos⟩, ?_, Close.close_requires_authorization hw hr ha⟩
  rw [← href, hlookup]
  exact hr

end Formal.Settings.Properties.Security
