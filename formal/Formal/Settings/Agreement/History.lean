import Formal.Settings.Properties.History
import Formal.Settings.Agreement.Mint
import Formal.Settings.Agreement.Burn
import Formal.Settings.Agreement.Propose
import Formal.Settings.Agreement.Apply
import Formal.Settings.Agreement.Close

/-!
# Settings: bounded compiled histories

The history may have any finite length. Each script invocation must have
one of the existing agreement shapes and be accepted by the pinned program
at the fixed parameters and step limit. Ledger transitions and single use
of inputs are independent premises. No action is selected by a burn premise.
-/

set_option autoImplicit false

namespace Formal.Settings.Agreement.History

open CardanoLedgerApi.V3 (ScriptContext TxInfo TxInInfo TxOut TxOutRef Datum
  validTxOutValue valueOf resolveInput findRedeemer)
open CardanoLedgerApi.V3.Contexts (validMintValue validScriptInfo)
open Formal.Common (validatorAccepts)
open Formal.Settings.Spec
open Formal.Settings.Common (AuthorizedBy)
open Formal.Settings.Script (mintValidator spendValidator)
open Formal.Settings.TxBuilder (fixedParams)
open Formal.Settings.Properties.MultiTx (Launch)
open Formal.Settings.Properties.Ledger

/-! ## Existing agreement bounds -/

/-- Every policy action supplies a bounded shape and compiled acceptance. -/
inductive PolicyCheck : ScriptContext → Prop where
  | mint (tx : Mint.MintTx) (hTok : tx.tokens.length < 3)
      (hIn : tx.inputs.length < 3) (hOut : tx.outputs.length < 3)
      (hSig : tx.signatories.length < 3)
      (hMint : validMintValue tx.mint = true)
      (hVal : (tx.outputs.all fun o => validTxOutValue o.value) = true)
      (ha : validatorAccepts tx.ctx mintValidator) : PolicyCheck tx.ctx
  | burn (tx : Burn.BurnTx) (hTok : tx.tokens.length < 3)
      (hBef : tx.before.length < 2) (hAft : tx.after.length < 2)
      (hMint : validMintValue tx.mint = true)
      (ha : validatorAccepts tx.ctx mintValidator) : PolicyCheck tx.ctx

/-- The spending redeemer is determined by the shape of the invocation.
All three actions are available, including in the final transaction. -/
inductive SpendCheck : ScriptContext → Prop where
  | propose (tx : Propose.ProposeTx)
      (c : Int) (hC : tx.datum.current = .I c)
      (hN : ∀ x, tx.datum.next = some x → ∃ n : Int, x = .I n)
      (hOut : tx.continuations.length < 2) (hSig : tx.signatories.length < 2)
      (hVal : (validTxOutValue tx.ownValue &&
        tx.continuations.all fun o => validTxOutValue o.value) = true)
      (ha : validatorAccepts tx.ctx spendValidator) : SpendCheck tx.ctx
  | apply (tx : Apply.ApplyTx)
      (c : Int) (hC : tx.datum.current = .I c)
      (hN : ∀ x, tx.datum.next = some x → ∃ n : Int, x = .I n)
      (hOut : tx.continuations.length < 2) (hSig : tx.signatories.length < 2)
      (hVal : (validTxOutValue tx.ownValue &&
        tx.continuations.all fun o => validTxOutValue o.value) = true)
      (ha : validatorAccepts tx.ctx spendValidator) : SpendCheck tx.ctx
  | close (tx : Close.CloseTx) (hSig : tx.signatories.length < 3)
      (hTok : tx.tokens.length < 3) (hBef : tx.before.length < 2)
      (hAft : tx.after.length < 2) (hMint : validMintValue tx.mint = true)
      (ha : validatorAccepts tx.ctx spendValidator) : SpendCheck tx.ctx

theorem PolicyCheck.sound {ctx : ScriptContext} (h : PolicyCheck ctx) :
    specAccepts fixedParams ctx = true := by
  cases h with
  | mint tx ht hi ho hs hm hv ha => exact Mint.mint_sound tx ht hi ho hs hm hv ha
  | burn tx ht hb hf hm ha => exact Burn.burn_sound tx ht hb hf hm ha

theorem SpendCheck.sound {ctx : ScriptContext} (h : SpendCheck ctx) :
    specAccepts fixedParams ctx = true := by
  cases h with
  | propose tx c hc hn ho hs hv ha => exact Propose.propose_sound tx c hc hn ho hs hv ha
  | apply tx c hc hn ho hs hv ha => exact Apply.apply_sound tx c hc hn ho hs hv ha
  | close tx hs ht hb hf hm ha => exact Close.close_sound tx hs ht hb hf hm ha

/-! ## From compiled checks to model steps -/

/-- Script purposes share the same transaction information. The spending
input resolves at the recorded reference and the V3 script-info check
ties its datum and redeemer to the ledger. -/
structure CheckedStep (l : Launch) (before : List TxInInfo)
    (tx : TxInfo) (after : List TxInInfo) : Prop
    extends Transition fixedParams l.policy before tx after where
  singleUse : ∀ ref, resolveInput ref l.ctx.scriptContextTxInfo.txInfoInputs ≠ none →
    resolveInput ref tx.txInfoInputs = none
  minting : (∃ name, valueOf l.policy name tx.txInfoMint ≠ 0) →
    ∃ r, findRedeemer (.Minting l.policy) tx.txInfoRedeemers = some r ∧
      PolicyCheck ⟨tx, r, .MintingScript l.policy⟩
  spending : ∀ i ∈ tx.txInfoInputs,
    i.txInInfoResolved.txOutAddress.addressCredential = .ScriptCredential l.policy →
    ∃ raw r,
      let ctx : ScriptContext := ⟨tx, r, .SpendingScript i.txInInfoOutRef raw⟩
      validScriptInfo ctx = true ∧ ownInputOf ctx = some i.txInInfoResolved ∧ SpendCheck ctx

/-- The compiled launch selects the start output. Each later transaction
may update it, retire it, or leave it untouched. -/
inductive CheckedHistory (l : Launch) (start : TxOut) : List TxInInfo → Prop where
  | launch {before after}
      (empty : ∀ name, supply { fixedParams with tokenName := name } l.policy before = 0)
      (checked : PolicyCheck l.ctx)
      (hsi : l.ctx.scriptContextScriptInfo = .MintingScript l.policy)
      (hr : mintRedeemerOf l.ctx = some (.mint l.outIx))
      (selected : outputAt l.ctx.scriptContextTxInfo.txInfoOutputs l.outIx = some start)
      (canonical : validTxOutValue start.txOutValue = true)
      (step : Transition fixedParams l.policy before l.ctx.scriptContextTxInfo after) :
      CheckedHistory l start after
  | next {before tx after} (past : CheckedHistory l start before)
      (step : CheckedStep l before tx after) : CheckedHistory l start after

variable {l : Launch} {start : TxOut} {before after : List TxInInfo} {tx : TxInfo}

theorem CheckedStep.toModel (s : CheckedStep l before tx after) :
    Later fixedParams l before tx after := by
  refine ⟨s.toTransition, s.singleUse, ?_, ?_⟩
  · intro h
    obtain ⟨r, hlookup, hcheck⟩ := s.minting h
    exact ⟨r, hlookup, hcheck.sound⟩
  · intro i hi haddr
    obtain ⟨raw, r, hv, hw, hcheck⟩ := s.spending i hi haddr
    let ctx : ScriptContext := ⟨tx, r, .SpendingScript i.txInInfoOutRef raw⟩
    have hsi : ctx.scriptContextScriptInfo = .SpendingScript i.txInInfoOutRef raw := rfl
    exact ⟨raw, r, (valid_spend_input hsi hv).1, hw, hcheck.sound⟩

theorem CheckedHistory.toModel (h : CheckedHistory l start after) :
    Properties.Ledger.History fixedParams l start after := by
  induction h with
  | launch empty check hsi hr selected canonical step =>
    exact .launch empty ⟨check.sound, hsi, hr⟩ selected canonical step
  | next _ step ih => exact .next ih step.toModel

/-- SET-019. Every live NFT holder in the bounded compiled history has a
paired datum and keeps the address and non-ADA value selected at launch. -/
theorem holder_at_launch_address (h : CheckedHistory l start after) :
    ∀ i ∈ after, 0 < nftUnits fixedParams l.policy i.txInInfoResolved →
      AtLaunchAddress start i.txInInfoResolved :=
  h.toModel.invariant.custody

/-- SET-018. A net burn in a bounded compiled history consumes the unique
live NFT holder with a recorded Close and applier authorization. -/
theorem burn_requires_authorized_close (past : CheckedHistory l start before)
    (step : CheckedStep l before tx after)
    (hburn : (valueOf l.policy fixedParams.tokenName tx.txInfoMint : Int) < 0) :
    supply fixedParams l.policy before = 1 ∧ supply fixedParams l.policy after = 0 ∧
    valueOf l.policy fixedParams.tokenName tx.txInfoMint = -1 ∧
    ∃ i ∈ tx.txInfoInputs, i ∈ before ∧ nftUnits fixedParams l.policy i.txInInfoResolved = 1 ∧
      (∀ j ∈ before, 0 < nftUnits fixedParams l.policy j.txInInfoResolved → j = i) ∧
      AtLaunchAddress start i.txInInfoResolved ∧
      (findRedeemer (.Spending i.txInInfoOutRef) tx.txInfoRedeemers).bind spendRedeemerOfData =
        some .close ∧ AuthorizedBy fixedParams.applyAuth tx :=
  burn_from_launch past.toModel step.toModel hburn

/-- SET-020 for genuine holders. Only the preceding history is shape-bounded.
The new spend may have arbitrary transaction structure. It must resolve a
holder in that history and satisfy the V3 script-info predicate, but need
not be accepted. The storage guarantee below also holds before any spend. -/
theorem holder_datum (past : CheckedHistory l start before)
    {ctx : ScriptContext} {ref : TxOutRef} {raw : Option Datum} {own : TxOut}
    (hinputs : ctx.scriptContextTxInfo.txInfoInputs ⊆ before)
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref raw)
    (hv : validScriptInfo ctx = true)
    (hown : ownInputOf ctx = some own) (hnft : 0 < nftUnits fixedParams l.policy own) :
    ∃ d, raw = some (datumData d) ∧ spendDatumOf ctx = some d ∧ Properties.MultiTx.WellFormed d :=
  past.toModel.holder_datum hinputs hsi hv hown hnft

/-- SET-020. Each genuine live output stores the complete paired datum
inline. This excludes a datum hash even if a witness could resolve it. -/
theorem holder_inline_datum (past : CheckedHistory l start before)
    {i : TxInInfo} (hi : i ∈ before)
    (hnft : 0 < nftUnits fixedParams l.policy i.txInInfoResolved) :
    ∃ d, i.txInInfoResolved.txOutDatum = .OutputDatum (datumData d) ∧
      Properties.MultiTx.WellFormed d :=
  (holder_at_launch_address past i hi hnft).datum

end Formal.Settings.Agreement.History
