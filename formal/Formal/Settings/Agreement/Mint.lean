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
open CardanoLedgerApi.V3.Contexts (validMintValue txInfoInputsToListData)
open CardanoLedgerApi.V1.Contexts (validTxOutValue)

open CardanoLedgerApi.IsData.Class (IsData toTerm)
open CardanoLedgerApi.V2.Contexts (txInfoOutputsToListData)
open CardanoLedgerApi.V3 (CurrencySymbol TxInInfo TxOut)
open PlutusCore.Data (Data)

/-- Mint reads input references. Expose each reference so the proof can leave the
encoded resolved output arbitrary. -/
private theorem encodeInput (i : TxInInfo) (xs : List TxInInfo) :
    txInfoInputsToListData (i :: xs) =
      Data.Constr 0 [IsData.toData i.txInInfoOutRef, IsData.toData i.txInInfoResolved] :: txInfoInputsToListData xs := rfl

private theorem encodeOut (o : TxOut) (xs : List TxOut) :
    txInfoOutputsToListData (o :: xs) = IsData.toData o :: txInfoOutputsToListData xs := rfl

/-- Expose the fields Mint checks without branching on every possible combination
of credentials, staking parts, datums and reference scripts. The ledger encoder
determines each witness. -/
private theorem outputView (o : TokenOut) (policy : CurrencySymbol) :
    ∃ (cred st : Data) (tag : Int) (args : List Data) (refTag : Int) (extra : List Data),
      IsData.toData o.toTxOut = .Constr 0 [.Constr 0 [cred, st], .Map o.value,
        .Constr tag args, .Constr refTag extra] ∧
      (cred = .Constr 1 [.B policy] ↔ o.address.addressCredential = .ScriptCredential policy) ∧
      (match o.datum with
       | .OutputDatum d => tag = 2 ∧ args = [d]
       | _ => tag ≠ 2) ∧
      (refTag = 1 ↔ o.refScript = none) := by
  rcases o with ⟨⟨cred, stake⟩, ada, cs, name, qty, datum, ref⟩
  refine ⟨IsData.toData cred, IsData.toData stake, ?_⟩
  have hc : IsData.toData cred = .Constr 1 [.B policy] ↔ cred = .ScriptCredential policy := by
    cases cred <;> simp [IsData.toData, CardanoLedgerApi.IsData.Class.mkDataConstr]
  cases datum <;> cases ref <;>
    exact ⟨_, _, _, _, rfl, hc, by simp, by simp⟩

private theorem mint_agrees (tx : MintTx) (hTok : tx.tokens.length < 3)
    (hIn : tx.inputs.length < 3) (hOut : tx.outputs.length < 3)
    (hSig : tx.signatories.length < 3)
    (hMint : validMintValue tx.mint = true)
    (hVal : (tx.outputs.all fun o => validTxOutValue o.value) = true) :
    Agrees mintValidator tx.ctx := by
  rcases tx with ⟨policy, outIx, tokens, inputs, outputs, sigs, rest⟩
  simp only [MintTx.mint] at hTok hIn hOut hSig hMint hVal
  unfold Agrees Sound Complete Formal.Common.validatorAccepts
  simp only [MintTx.ctx, toTerm, IsData.toData, MintTx.mint]
  rcases inputs with _ | ⟨i, _ | ⟨j, _ | ⟨_, _⟩⟩⟩
  · clear hTok hIn hOut hSig hMint hVal
    blaster
  case cons.cons.cons => simp at hIn; omega
  all_goals
    simp only [encodeInput]
    generalize IsData.toData i.txInInfoResolved = resolved
    try generalize IsData.toData j.txInInfoResolved = resolved'
    rcases outputs with _ | ⟨o, _ | ⟨o', _ | ⟨_, _⟩⟩⟩
    · clear hTok hIn hOut hSig hMint hVal
      blaster
    case cons.cons.cons => simp at hOut; omega
  all_goals
    simp only [List.map, encodeOut]
    obtain ⟨_, _, _, _, _, _, ho, hc, hd, hr⟩ := outputView o policy
    rw [ho]
    clear ho
    try
      obtain ⟨_, _, _, _, _, _, ho', hc', hd', hr'⟩ := outputView o' policy
      rw [ho']
      clear ho'
    rcases tokens with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩⟩
    · cases hMint
    case cons.cons.cons => simp at hTok; omega
  all_goals
    rcases sigs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
    case cons.cons.cons => simp at hSig; omega
  all_goals
    clear hTok hIn hOut hSig
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true] at hVal
    blaster

theorem mint_sound (tx : MintTx) (hTok : tx.tokens.length < 3)
    (hIn : tx.inputs.length < 3) (hOut : tx.outputs.length < 3)
    (hSig : tx.signatories.length < 3)
    (hMint : validMintValue tx.mint = true)
    (hVal : (tx.outputs.all fun o => validTxOutValue o.value) = true) :
    Sound mintValidator tx.ctx :=
  (mint_agrees tx hTok hIn hOut hSig hMint hVal).1

theorem mint_complete (tx : MintTx) (hTok : tx.tokens.length < 3)
    (hIn : tx.inputs.length < 3) (hOut : tx.outputs.length < 3)
    (hSig : tx.signatories.length < 3)
    (hMint : validMintValue tx.mint = true)
    (hVal : (tx.outputs.all fun o => validTxOutValue o.value) = true) :
    Complete mintValidator tx.ctx :=
  (mint_agrees tx hTok hIn hOut hSig hMint hVal).2

end Formal.Settings.Agreement.Mint
