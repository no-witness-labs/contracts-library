import CardanoLedgerApi.V3
import Formal.Settings.Spec
import Formal.Settings.Common
import Formal.Settings.Properties.Propose
import Formal.Settings.Properties.Apply
import Formal.Settings.Properties.Close

/-!
# Settings: NFT retirement and input resolution

`burn_requires_authorized_close` derives the spend of the live Settings input,
its recorded Close redeemer and the applier's authorization from a net burn.

The instance history supplies the input supply bound and custody. The ledger
supplies conservation. Spend acceptance is a premise about the Lean model.
-/

namespace Formal.Settings.Properties.Ledger

open CardanoLedgerApi.V3
open Formal.Settings.Spec
open Formal.Settings.Common

/-! ## NFT quantities

Canonical inputs and outputs have nonnegative quantities. The mint quantity
stays signed so that a burn contributes a negative amount. -/

noncomputable def nftUnits (p : Params) (policy : CurrencySymbol) (o : TxOut) : Nat :=
  (valueOf policy p.tokenName (withoutLovelace o.txOutValue)).toNat

noncomputable def inputUnits (p : Params) (policy : CurrencySymbol) (info : TxInfo) : Nat :=
  (info.txInfoInputs.map (fun i => nftUnits p policy i.txInInfoResolved)).sum

noncomputable def outputUnits (p : Params) (policy : CurrencySymbol) (info : TxInfo) : Nat :=
  (info.txInfoOutputs.map (nftUnits p policy)).sum

/-! ## Assumptions -/

/-- Each input at the script resolves and passes the model with the redeemer
recorded for that reference in this transaction. The datum is existential. -/
def SpendsAccepted (p : Params) (policy : CurrencySymbol) (info : TxInfo) : Prop :=
  ∀ i ∈ info.txInfoInputs,
    i.txInInfoResolved.txOutAddress.addressCredential = .ScriptCredential policy →
    ∃ (raw : Option Datum) (r : Redeemer),
      findRedeemer (.Spending i.txInInfoOutRef) info.txInfoRedeemers = some r ∧
      let ctx : ScriptContext := ⟨info, r, .SpendingScript i.txInInfoOutRef raw⟩
      ownInputOf ctx = some i.txInInfoResolved ∧ specAccepts p ctx = true

/-- The transaction consumes at most one unit of the configured NFT. -/
def InputSupplyBound (p : Params) (policy : CurrencySymbol) (info : TxInfo) : Prop :=
  inputUnits p policy info ≤ 1

/-- Output units equal input units plus the signed mint quantity. -/
def NftConserved (p : Params) (policy : CurrencySymbol) (info : TxInfo) : Prop :=
  (outputUnits p policy info : Int) =
    (inputUnits p policy info : Int) + valueOf policy p.tokenName info.txInfoMint

/-- Any input carrying the NFT is the live output at the Settings script.
This holds vacuously if the transaction has no such input. -/
def LiveCustody (p : Params) (policy : CurrencySymbol) (live : TxOutRef) (info : TxInfo) : Prop :=
  ∀ i ∈ info.txInfoInputs, 0 < nftUnits p policy i.txInInfoResolved →
    i.txInInfoOutRef = live ∧
    i.txInInfoResolved.txOutAddress.addressCredential = .ScriptCredential policy

/-! ## Lemmas -/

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

/-! ## Main theorem -/

/-- SET-018. Burning the configured NFT requires an authorized Close of the
same instance in the same transaction. -/
theorem burn_requires_authorized_close {policy : CurrencySymbol} {live : TxOutRef}
    {info : TxInfo} (hburn : (valueOf policy p.tokenName info.txInfoMint : Int) < 0)
    (hvalid : SpendsAccepted p policy info)
    (hcap : InputSupplyBound p policy info)
    (hbalance : NftConserved p policy info)
    (hcustody : LiveCustody p policy live info) :
    (∃ i ∈ info.txInfoInputs, i.txInInfoOutRef = live ∧ 0 < nftUnits p policy i.txInInfoResolved) ∧
    (findRedeemer (.Spending live) info.txInfoRedeemers).bind spendRedeemerOfData = some .close ∧
    AuthorizedBy p.applyAuth info := by
  obtain ⟨hin, hout⟩ := burn_balance hburn hcap hbalance
  obtain ⟨q, hq, hpos⟩ := Nat.sum_pos_iff_exists_pos.mp hin
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  obtain ⟨href, haddr⟩ := hcustody i hi hpos
  obtain ⟨raw, r, hlookup, hw, ha⟩ := hvalid i hi haddr
  have hr := close_of_no_continuation hw ha (by
    change ∀ o ∈ info.txInfoOutputs, withoutLovelace o.txOutValue ≠ _
    intro o ho he
    have hsame : nftUnits p policy o = nftUnits p policy i.txInInfoResolved := by
      simp only [nftUnits, he]
    have hpositive : 0 < outputUnits p policy info := Nat.sum_pos_iff_exists_pos.mpr
      ⟨nftUnits p policy o, List.mem_map.mpr ⟨o, ho, rfl⟩, hsame.symm ▸ hpos⟩
    exact (Nat.ne_of_gt hpositive) hout)
  refine ⟨⟨i, hi, href, hpos⟩, ?_, Close.close_requires_authorization hw hr ha⟩
  rw [← href, hlookup]
  exact hr

/-! ## Resolving a producer output by reference -/

open CardanoLedgerApi.V3.Contexts (validScriptInfo validInputDatum)

/-- Every input from this producer resolves to the output at its recorded
index. This is the cross-transaction fact missing from a single TxInfo. -/
def ResolvesOutputs (producer consumer : TxInfo) : Prop :=
  ∀ i ∈ consumer.txInfoInputs, i.txInInfoOutRef.txOutRefId = producer.txInfoId →
    outputAt producer.txInfoOutputs i.txInInfoOutRef.txOutRefIdx = some i.txInInfoResolved

private theorem resolved_input_mem {ref : TxOutRef} {inputs : List TxInInfo} {i : TxInInfo}
    (h : resolveInput ref inputs = some i) :
    i ∈ inputs ∧ i.txInInfoOutRef = ref := by
  induction inputs with
  | nil => contradiction
  | cons j inputs ih =>
    change (if j.txInInfoOutRef == ref then some j else resolveInput ref inputs) = some i at h
    split at h
    · rename_i hj
      cases h
      exact ⟨List.mem_cons_self, eq_of_beq hj⟩
    · obtain ⟨hi, he⟩ := ih h
      exact ⟨List.mem_cons_of_mem j hi, he⟩

/-- Resolving a spending purpose recovers the referenced input and its
recorded redeemer. An inline datum is delivered unchanged. The input may
appear anywhere in the input list. -/
theorem valid_spend_input {ctx : ScriptContext} {ref : TxOutRef} {raw : Option Datum}
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref raw)
    (hv : validScriptInfo ctx = true) :
    findRedeemer (.Spending ref) ctx.scriptContextTxInfo.txInfoRedeemers =
        some ctx.scriptContextRedeemer ∧
    ∃ i ∈ ctx.scriptContextTxInfo.txInfoInputs,
      i.txInInfoOutRef = ref ∧ ownInputOf ctx = some i.txInInfoResolved ∧
      ∀ data, i.txInInfoResolved.txOutDatum = .OutputDatum data → raw = some data := by
  cases hr : resolveInput ref ctx.scriptContextTxInfo.txInfoInputs with
  | none => simp [validScriptInfo, hsi, hr] at hv
  | some i =>
    simp only [validScriptInfo, hsi, hr, Bool.and_eq_true] at hv
    obtain ⟨hred, _, hd⟩ := hv
    obtain ⟨him, href⟩ := resolved_input_mem hr
    refine ⟨eq_of_beq hred, i, him, href, by simp [ownInputOf, hsi, hr], ?_⟩
    intro data he
    cases raw <;> simp [validInputDatum, he] at hd ⊢
    exact hd

/-- The script purpose selects the producer by id and output index. Ledger
resolution and the V3 script-info rule then give the output and its datum. -/
theorem referenced_output {producer : TxInfo} {ctx : ScriptContext}
    {outIx : Int} {raw : Option Datum}
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ⟨producer.txInfoId, outIx⟩ raw)
    (hv : validScriptInfo ctx = true)
    (hledger : ResolvesOutputs producer ctx.scriptContextTxInfo) :
    outputAt producer.txInfoOutputs outIx = ownInputOf ctx ∧
    ∀ o data, ownInputOf ctx = some o → o.txOutDatum = .OutputDatum data →
      raw = some data := by
  obtain ⟨_, i, hi, href, hown, hd⟩ := valid_spend_input hsi hv
  have hout := hledger i hi (by rw [href])
  rw [href] at hout
  refine ⟨hout.trans hown.symm, ?_⟩
  intro o data he
  rw [hown] at he
  cases he
  exact hd data

end Formal.Settings.Properties.Ledger
