import Formal.Settings.Properties.MultiTx
import Formal.Settings.Agreement.Mint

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
open Formal.Settings.Script (mintValidator)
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

end Formal.Settings.Agreement.PendingPair
