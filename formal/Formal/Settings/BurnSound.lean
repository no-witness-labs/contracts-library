import Blaster
import CardanoLedgerApi.V3
import Formal.Settings.Spec
import Formal.Settings.Script
import Formal.Settings.TxBuilder

/-!
# Burn: soundness

Everything the compiled mint handler accepts as a burn, the spec accepts.

The bound: fewer than 3 tokens under the own policy. Everything else is arbitrary.
-/

namespace Formal.Settings.BurnSound

open Formal.Settings.Script (mintValidator)
open Formal.Settings.TxBuilder

theorem burn_sound (tx : BurnTx) (hTok : tx.tokens.length < 3) :
    Sound mintValidator tx.ctx := by
  rcases tx with ⟨policy, tokens, rest⟩
  simp only at hTok
  unfold Sound
  repeat' (first
    | (simp only [List.length_cons, List.length_nil] at hTok; exfalso; omega)
    | (rcases tokens with _ | ⟨⟨_, _⟩, tokens⟩))
  all_goals (clear hTok; blaster)

end Formal.Settings.BurnSound
