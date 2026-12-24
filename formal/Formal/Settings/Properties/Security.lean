import Formal.Settings.Properties.Propose
import Formal.Settings.Properties.Apply
import Formal.Settings.Properties.Close

/-!
# Settings NFT retirement

These are theorems about `specAccepts`. The ledger premises for SET-018 are
explicit. No theorem in this module assumes agreement with the compiled script.
-/

namespace Formal.Settings.Properties.Security

open CardanoLedgerApi.V3
open Formal.Settings.Spec
open Formal.Settings.Common

variable {p : Params}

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
