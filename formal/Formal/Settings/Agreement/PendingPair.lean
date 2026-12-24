import Formal.Settings.Properties.MultiTx
import Formal.Settings.Agreement.Mint
import Formal.Settings.Agreement.Propose
import Formal.Settings.Agreement.Apply

/-!
# Settings: pending value and deadline (SET-019)

Compiled acceptance implies that the output at `outIx` exists and carries
a well-formed inline datum. Each result uses the corresponding soundness
theorem with its original transaction bounds, fixed parameters and step limit.
-/

set_option autoImplicit false

namespace Formal.Settings.Agreement.PendingPair

open CardanoLedgerApi.V3 (ScriptContext validTxOutValue)
open CardanoLedgerApi.V3.Contexts (validMintValue)
open Formal.Common (validatorAccepts)
open Formal.Settings.Spec
open Formal.Settings.Common (spend_parts)
open Formal.Settings.Script (mintValidator spendValidator)
open Formal.Settings.TxBuilder (fixedParams)
open Formal.Settings.Properties.MultiTx

/-- The selected output exists and its inline datum has both pending fields
or neither. No subsequent spend is required. -/
def WellFormedAt (ctx : ScriptContext) (outIx : Int) : Prop :=
  ∃ o, outputAt ctx.scriptContextTxInfo.txInfoOutputs outIx = some o ∧
    ∃ d : SettingsDatum, o.txOutDatum = .OutputDatum (datumData d) ∧ WellFormed d

/-- SET-019 at launch, under the bounds of `mint_sound`. -/
theorem mint_output_wellformed (tx : Mint.MintTx) (hTok : tx.tokens.length < 3)
    (hIn : tx.inputs.length < 3) (hOut : tx.outputs.length < 3)
    (hSig : tx.signatories.length < 3)
    (hMint : validMintValue tx.mint = true)
    (hVal : (tx.outputs.all fun o => validTxOutValue o.value) = true)
    (h : validatorAccepts tx.ctx mintValidator) :
    WellFormedAt tx.ctx tx.outIx := by
  have ha := Mint.mint_sound tx hTok hIn hOut hSig hMint hVal h
  have hl : Launch.Accepted fixedParams ⟨tx.ctx, tx.policy, tx.outIx⟩ := ⟨ha, rfl, rfl⟩
  obtain ⟨o, _, ho, _⟩ := Properties.Mint.mint_requires_output hl.2.1 hl.2.2 ha
  exact ⟨o, ho, live_output_wellformed (p := fixedParams) (.inl ⟨_, hl, ho⟩)⟩

/-- Both updates select a continuation. Recover the input and datum from
acceptance so callers need no additional resolution or decoding hypotheses. -/
private theorem update_output_wellformed {ctx : ScriptContext} {outIx : Int}
    (hsi : ∃ ref raw, ctx.scriptContextScriptInfo = .SpendingScript ref raw)
    (hr : spendRedeemerOf ctx = some (.propose outIx) ∨
      spendRedeemerOf ctx = some (.apply outIx))
    (ha : specAccepts fixedParams ctx = true) :
    WellFormedAt ctx outIx := by
  cases hown : ownInputOf ctx with
  | none =>
    obtain ⟨ref, raw, hsp⟩ := hsi
    have hs : specSpend fixedParams ctx = true := by simpa [specAccepts, hsp] using ha
    simp [specSpend, hown] at hs
  | some own =>
    obtain ⟨d, _, hd, _, _⟩ := spend_parts hown ha
    rcases hr with hr | hr
    · obtain ⟨o, _, ho, _⟩ := Properties.Propose.propose_requires_continuation hown hd hr ha
      have hs : Step.Accepted fixedParams ⟨ctx, own, d, .propose outIx⟩ := ⟨ha, hown, hd, hr⟩
      exact ⟨o, ho, live_output_wellformed (p := fixedParams) (.inr ⟨_, hs, ho⟩)⟩
    · obtain ⟨o, _, ho, _⟩ := Properties.Apply.apply_requires_continuation hown hd hr ha
      have hs : Step.Accepted fixedParams ⟨ctx, own, d, .apply outIx⟩ := ⟨ha, hown, hd, hr⟩
      exact ⟨o, ho, live_output_wellformed (p := fixedParams) (.inr ⟨_, hs, ho⟩)⟩

/-- SET-019 after a proposal, under the bounds of `propose_sound`. -/
theorem propose_output_wellformed (tx : Propose.ProposeTx)
    (c : Int) (hC : tx.datum.current = .I c)
    (hN : ∀ x, tx.datum.next = some x → ∃ n : Int, x = .I n)
    (hOut : tx.continuations.length < 2) (hSig : tx.signatories.length < 2)
    (hVal : (validTxOutValue tx.ownValue &&
      tx.continuations.all fun o => validTxOutValue o.value) = true)
    (h : validatorAccepts tx.ctx spendValidator) :
    WellFormedAt tx.ctx tx.outIx :=
  update_output_wellformed ⟨tx.ownRef, _, rfl⟩ (.inl rfl)
    (Propose.propose_sound tx c hC hN hOut hSig hVal h)

/-- SET-019 after an application, under the bounds of `apply_sound`. -/
theorem apply_output_wellformed (tx : Apply.ApplyTx)
    (c : Int) (hC : tx.datum.current = .I c)
    (hN : ∀ x, tx.datum.next = some x → ∃ n : Int, x = .I n)
    (hOut : tx.continuations.length < 2) (hSig : tx.signatories.length < 2)
    (hVal : (validTxOutValue tx.ownValue &&
      tx.continuations.all fun o => validTxOutValue o.value) = true)
    (h : validatorAccepts tx.ctx spendValidator) :
    WellFormedAt tx.ctx tx.outIx :=
  update_output_wellformed ⟨tx.ownRef, _, rfl⟩ (.inr rfl)
    (Apply.apply_sound tx c hC hN hOut hSig hVal h)

/-- SET-019 to SET-020. If the next spend consumes the selected output
and the ledger supplies its inline datum, the spending datum decodes with
both pending fields present or both absent. The spend need not be accepted. -/
theorem linked_spend_datum_decodes {producer spend : ScriptContext} {outIx : Int}
    (houtput : WellFormedAt producer outIx)
    (hlink : outputAt producer.scriptContextTxInfo.txInfoOutputs outIx = ownInputOf spend)
    (hinline : ∀ o raw, ownInputOf spend = some o → o.txOutDatum = .OutputDatum raw →
      ∃ ref, spend.scriptContextScriptInfo = .SpendingScript ref (some raw)) :
    ∃ d : SettingsDatum, spendDatumOf spend = some d ∧ WellFormed d := by
  obtain ⟨o, ho, d, hd, hw⟩ := houtput
  rw [hlink] at ho
  obtain ⟨ref, hsi⟩ := hinline o _ ho hd
  exact ⟨d, by simp [spendDatumOf, hsi, Common.datumOfData_datumData], hw⟩

end Formal.Settings.Agreement.PendingPair
