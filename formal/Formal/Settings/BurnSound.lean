import Blaster
import CardanoLedgerApi.V3
import Formal.Settings.Spec
import Formal.Settings.Script
import Formal.Settings.TxBuilder

/-!
# Burn: soundness

Everything the compiled mint handler accepts as a burn, the spec accepts.

The bounds: fewer than 3 tokens under the own policy, and fewer than 2 entries under
other policies before and after it in the mint. Everything else is arbitrary.

The ledger rule `validMintValue` is a hypothesis: the mint has no ADA, its policies
are in ascending order, and no quantity is 0. The validator relies on the order:
its search in the mint stops at a larger policy.
-/

namespace Formal.Settings.BurnSound

open Formal.Settings.Script (mintValidator)
open Formal.Settings.TxBuilder
open CardanoLedgerApi.V3.Contexts (validMintValue)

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

end Formal.Settings.BurnSound
