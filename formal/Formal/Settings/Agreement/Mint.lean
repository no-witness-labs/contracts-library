import Blaster
import CardanoLedgerApi.V3
import Formal.Settings.Spec
import Formal.Settings.Script
import Formal.Settings.TxBuilder

/-!
# Mint (launch): agreement

The compiled mint handler and the spec agree on the `MintTx` shape:

- `mint_sound`: everything the validator accepts as a launch, the spec accepts.
- `mint_complete`: everything the spec accepts as a launch, the validator accepts.

The bounds: fewer than 3 tokens under the own policy, fewer than 3 inputs, fewer
than 3 outputs and fewer than 3 signatories. `out_ix`, the inputs (with or without
the seed), the addresses, datums and reference scripts of the outputs, and the
rest of the transaction are arbitrary.

Two ledger rules are hypotheses:

- `validMintValue`: the mint has no ADA, and no quantity is 0.
- `validTxOutValue` for each output: ADA first and positive, the policies in
  order, and positive quantities.
-/

namespace Formal.Settings.Agreement.Mint

open Formal.Settings.Script (mintValidator)
open Formal.Settings.TxBuilder
open CardanoLedgerApi.V3.Contexts (validMintValue)
open CardanoLedgerApi.V1.Contexts (validTxOutValue)

theorem mint_sound (tx : MintTx) (hTok : tx.tokens.length < 3)
    (hIn : tx.inputs.length < 3) (hOut : tx.outputs.length < 3)
    (hSig : tx.signatories.length < 3)
    (hMint : validMintValue tx.mint = true)
    (hVal : (tx.outputs.all fun o => validTxOutValue o.value) = true) :
    Sound mintValidator tx.ctx := by
  rcases tx with ⟨policy, outIx, tokens, inputs, outputs, sigs, rest⟩
  simp only at hTok hIn hOut hSig
  unfold Sound
  repeat' (first
    | (simp only [List.length_cons, List.length_nil] at hTok hIn hOut hSig; exfalso; omega)
    | (rcases tokens with _ | ⟨⟨_, _⟩, tokens⟩)
    | (rcases inputs with _ | ⟨_, inputs⟩)
    | (rcases outputs with _ | ⟨⟨_, _, _, _, _, _, _⟩, outputs⟩)
    | (rcases sigs with _ | ⟨_, sigs⟩))
  all_goals (clear hTok hIn hOut hSig; revert hMint hVal; blaster)

theorem mint_complete (tx : MintTx) (hTok : tx.tokens.length < 3)
    (hIn : tx.inputs.length < 3) (hOut : tx.outputs.length < 3)
    (hSig : tx.signatories.length < 3)
    (hMint : validMintValue tx.mint = true)
    (hVal : (tx.outputs.all fun o => validTxOutValue o.value) = true) :
    Complete mintValidator tx.ctx := by
  rcases tx with ⟨policy, outIx, tokens, inputs, outputs, sigs, rest⟩
  simp only at hTok hIn hOut hSig
  unfold Complete
  repeat' (first
    | (simp only [List.length_cons, List.length_nil] at hTok hIn hOut hSig; exfalso; omega)
    | (rcases tokens with _ | ⟨⟨_, _⟩, tokens⟩)
    | (rcases inputs with _ | ⟨_, inputs⟩)
    | (rcases outputs with _ | ⟨⟨_, _, _, _, _, _, _⟩, outputs⟩)
    | (rcases sigs with _ | ⟨_, sigs⟩))
  all_goals (clear hTok hIn hOut hSig; revert hMint hVal; blaster)

end Formal.Settings.Agreement.Mint
