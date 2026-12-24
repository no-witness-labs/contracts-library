import Blaster
import CardanoLedgerApi.V3
import Formal.Settings.Spec
import Formal.Settings.Script
import Formal.Settings.TxBuilder

/-!
# Close: agreement

The compiled spend handler and the spec agree on the `CloseTx` shape:

- `close_sound`: everything the validator accepts as a close, the spec accepts.
- `close_complete`: everything the spec accepts as a close, the validator accepts.

The bounds: fewer than 3 signatories, fewer than 3 tokens under the own policy, and
fewer than 2 entries under other policies before and after it in the mint.
Everything else is arbitrary: the datum, the value of the Settings UTxO, the other
inputs, and the outputs.

The ledger rule `validMintValue` is a hypothesis, as for `Burn`.
-/

set_option autoImplicit false

namespace Formal.Settings.Agreement.Close

open PlutusCore.Data (Data)
open PlutusCore.Integer (Integer)
open CardanoLedgerApi.V1.Value (TokenName)
open CardanoLedgerApi.V3 (PubKeyHash ScriptContext ScriptHash TxInfo TxOutRef)
open CardanoLedgerApi.V3.Contexts (validMintValue)
open Formal.Settings.Spec (SettingsDatum)
open Formal.Settings.Script (spendValidator)
open Formal.Settings.TxBuilder

/-! ## The shape -/

/-- A close: the spend endpoint spends the Settings UTxO `ownRef` (at the script
`scriptHash`, holding `ownValue`, with the inline datum `datum`) with the redeemer
`Close`. The Settings UTxO is the first input, then the inputs of `rest`. The
signatories are `signatories`. The mint has the entries `before`, then the entry
under `scriptHash` with the tokens `tokens`, then the entries `after`. Everything
else comes from `rest`, since close does not read it. -/
structure CloseTx where
  ownRef      : TxOutRef
  scriptHash  : ScriptHash
  ownValue    : List (Data × Data)
  datum       : SettingsDatum
  signatories : List PubKeyHash
  tokens      : List (TokenName × Integer)
  before      : List OtherAsset
  after       : List OtherAsset
  rest        : TxInfo

/-- The mint of a close. -/
def CloseTx.mint (tx : CloseTx) : List (Data × Data) :=
  mintWith tx.scriptHash tx.tokens tx.before tx.after

def CloseTx.ctx (tx : CloseTx) : ScriptContext :=
  spendCtx
    { tx.rest with
      txInfoInputs := settingsInput tx.ownRef tx.scriptHash tx.ownValue tx.datum ::
        tx.rest.txInfoInputs
      txInfoSignatories := tx.signatories
      txInfoMint := tx.mint }
    tx.ownRef tx.datum .close

/-! ## Agreement -/

theorem close_sound (tx : CloseTx) (hSig : tx.signatories.length < 3)
    (hTok : tx.tokens.length < 3)
    (hBef : tx.before.length < 2) (hAft : tx.after.length < 2)
    (hMint : validMintValue tx.mint = true) :
    Sound spendValidator tx.ctx := by
  rcases tx with ⟨ownRef, sh, ownValue, ⟨cur, next, nextApply⟩, sigs, tokens, before, after, rest⟩
  simp only at hSig hTok hBef hAft
  unfold Sound
  repeat' (first
    | (simp only [List.length_cons, List.length_nil] at hSig hTok hBef hAft; exfalso; omega)
    | (rcases sigs with _ | ⟨_, sigs⟩)
    | (rcases tokens with _ | ⟨⟨_, _⟩, tokens⟩)
    | (rcases before with _ | ⟨⟨_, _, _⟩, before⟩)
    | (rcases after with _ | ⟨⟨_, _, _⟩, after⟩))
  all_goals (clear hSig hTok hBef hAft; revert hMint; blaster)

theorem close_complete (tx : CloseTx) (hSig : tx.signatories.length < 3)
    (hTok : tx.tokens.length < 3)
    (hBef : tx.before.length < 2) (hAft : tx.after.length < 2)
    (hMint : validMintValue tx.mint = true) :
    Complete spendValidator tx.ctx := by
  rcases tx with ⟨ownRef, sh, ownValue, ⟨cur, next, nextApply⟩, sigs, tokens, before, after, rest⟩
  simp only at hSig hTok hBef hAft
  unfold Complete
  repeat' (first
    | (simp only [List.length_cons, List.length_nil] at hSig hTok hBef hAft; exfalso; omega)
    | (rcases sigs with _ | ⟨_, sigs⟩)
    | (rcases tokens with _ | ⟨⟨_, _⟩, tokens⟩)
    | (rcases before with _ | ⟨⟨_, _, _⟩, before⟩)
    | (rcases after with _ | ⟨⟨_, _, _⟩, after⟩))
  all_goals (clear hSig hTok hBef hAft; revert hMint; blaster)

end Formal.Settings.Agreement.Close

