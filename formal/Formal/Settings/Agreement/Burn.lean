import Blaster
import CardanoLedgerApi.V3
import Formal.Settings.Spec
import Formal.Settings.Script
import Formal.Settings.TxBuilder

/-!
# Burn: agreement

The compiled mint handler and the spec agree on the `BurnTx` shape:

- `burn_sound`: everything the validator accepts as a burn, the spec accepts.
- `burn_complete`: everything the spec accepts as a burn, the validator accepts.

The bounds: fewer than 3 tokens under the own policy, and fewer than 2 entries under
other policies before and after it in the mint. Everything else is arbitrary.

The ledger rule `validMintValue` is a hypothesis: the mint has no ADA, its policies
are in ascending order, and no quantity is 0. The validator relies on the order:
its search in the mint stops at a larger policy.
-/

set_option autoImplicit false

namespace Formal.Settings.Agreement.Burn

open PlutusCore.Data (Data)
open PlutusCore.Integer (Integer)
open CardanoLedgerApi.V1.Value (CurrencySymbol TokenName)
open CardanoLedgerApi.V3 (ScriptContext TxInfo)
open CardanoLedgerApi.V3.Contexts (validMintValue)
open Formal.Settings.Spec (mintRedeemerData)
open Formal.Settings.Script (mintValidator)
open Formal.Settings.TxBuilder

/-! ## The shape -/

/-- A burn: the mint endpoint runs as the policy `policy` with the redeemer `Burn`.
The mint has the entries `before`, then the entry under `policy` with the tokens
`tokens` (name and quantity), then the entries `after`. Everything else comes from
`rest`, since burn does not read it. -/
structure BurnTx where
  policy : CurrencySymbol
  tokens : List (TokenName × Integer)
  before : List OtherAsset
  after  : List OtherAsset
  rest   : TxInfo

/-- The mint of a burn. -/
def BurnTx.mint (tx : BurnTx) : List (Data × Data) :=
  mintWith tx.policy tx.tokens tx.before tx.after

def BurnTx.ctx (tx : BurnTx) : ScriptContext :=
  { scriptContextTxInfo := { tx.rest with txInfoMint := tx.mint }
    scriptContextRedeemer := mintRedeemerData .burn
    scriptContextScriptInfo := .MintingScript tx.policy }

/-! ## Agreement -/

theorem burn_sound (tx : BurnTx) (hTok : tx.tokens.length < 3)
    (hBef : tx.before.length < 2) (hAft : tx.after.length < 2)
    (hMint : validMintValue tx.mint = true) :
    Sound mintValidator tx.ctx := by
  rcases tx with ⟨policy, tokens, before, after, rest⟩
  simp only at hTok hBef hAft
  unfold Sound
  repeat' (first
    | (simp only [List.length_cons, List.length_nil] at hTok hBef hAft; exfalso; omega)
    | (rcases tokens with _ | ⟨⟨_, _⟩, tokens⟩)
    | (rcases before with _ | ⟨⟨_, _, _⟩, before⟩)
    | (rcases after with _ | ⟨⟨_, _, _⟩, after⟩))
  all_goals (clear hTok hBef hAft; revert hMint; blaster)

theorem burn_complete (tx : BurnTx) (hTok : tx.tokens.length < 3)
    (hBef : tx.before.length < 2) (hAft : tx.after.length < 2)
    (hMint : validMintValue tx.mint = true) :
    Complete mintValidator tx.ctx := by
  rcases tx with ⟨policy, tokens, before, after, rest⟩
  simp only at hTok hBef hAft
  unfold Complete
  repeat' (first
    | (simp only [List.length_cons, List.length_nil] at hTok hBef hAft; exfalso; omega)
    | (rcases tokens with _ | ⟨⟨_, _⟩, tokens⟩)
    | (rcases before with _ | ⟨⟨_, _, _⟩, before⟩)
    | (rcases after with _ | ⟨⟨_, _, _⟩, after⟩))
  all_goals (clear hTok hBef hAft; revert hMint; blaster)

end Formal.Settings.Agreement.Burn
