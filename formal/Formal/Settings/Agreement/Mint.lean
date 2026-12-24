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
the seed) and the outputs they hold, the addresses (with any staking part), datums
and reference scripts of the outputs, and the rest of the transaction are arbitrary.

Two ledger rules are hypotheses:

- `validMintValue`: the mint has no ADA, its policies are in ascending order, and
  no quantity is 0.
- `validTxOutValue` for each output: ADA first and positive, the policies in
  order, and positive quantities.

## How the proof stays small

Before Blaster runs, the proof replaces the parts of the encoded context that the
validator does not read with unknown `Data` values:

- the output held by each input (the validator reads only the reference), and
- inside each output, the encoded credential, staking part, datum and reference
  script, with only the facts that the validator checks
  (`tokenOut_toData_view`).

The new goal holds for every value of these unknown parts, so it implies the
original goal. Blaster no longer expands every form of these fields.
-/

set_option autoImplicit false

namespace Formal.Settings.Agreement.Mint

open PlutusCore.Data (Data)
open PlutusCore.Integer (Integer)
open CardanoLedgerApi.IsData.Class (IsData toTerm)
open CardanoLedgerApi.V1.Value (TokenName)
open CardanoLedgerApi.V1.Contexts (validTxOutValue)
open CardanoLedgerApi.V3 (CurrencySymbol PubKeyHash ScriptContext TxInInfo TxInfo)
open CardanoLedgerApi.V3.Contexts (validMintValue)
open Formal.Settings.Spec (mintRedeemerData)
open Formal.Settings.Script (mintValidator)
open Formal.Settings.TxBuilder

/-! ## The shape -/

/-- A launch: the mint endpoint runs as the policy `policy` with the redeemer
`Mint { out_ix }`. The mint has one entry, under `policy`, with the tokens `tokens`.
The inputs are `inputs` (the seed may or may not be among them), the outputs are
`outputs`, and the signatories are `signatories`. Everything else comes from `rest`. -/
structure MintTx where
  policy      : CurrencySymbol
  outIx       : Integer
  tokens      : List (TokenName × Integer)
  inputs      : List TxInInfo
  outputs     : List TokenOut
  signatories : List PubKeyHash
  rest        : TxInfo

/-- The mint of a launch. -/
def MintTx.mint (tx : MintTx) : List (Data × Data) :=
  [assetEntry tx.policy tx.tokens]

def MintTx.ctx (tx : MintTx) : ScriptContext :=
  { scriptContextTxInfo :=
      { tx.rest with
        txInfoInputs := tx.inputs
        txInfoOutputs := tx.outputs.map TokenOut.toTxOut
        txInfoSignatories := tx.signatories
        txInfoMint := tx.mint }
    scriptContextRedeemer := mintRedeemerData (.mint tx.outIx)
    scriptContextScriptInfo := .MintingScript tx.policy }

/-! ## Encoding view

The list lemmas `txInfoInputsToListData_cons` and `txInfoOutputsToListData_cons`
are in TxBuilder. -/

/-- The encoded output has a fixed outer form with unknown parts. The only facts
about the parts are the ones the validator checks: whether the credential is the
script credential, whether the datum is inline (and which datum it is), and
whether there is no reference script. -/
private theorem tokenOut_toData_view (o : TokenOut) (policy : CurrencySymbol) :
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

/-! ## Agreement -/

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
  -- Inputs: 0, 1 or 2. With no input there is no seed, so both sides reject.
  rcases inputs with _ | ⟨i, _ | ⟨j, _ | ⟨_, _⟩⟩⟩
  · clear hTok hIn hOut hSig hMint hVal
    blaster
  case cons.cons.cons => simp at hIn; omega
  -- Replace the output held by each input with an unknown value.
  all_goals
    simp only [txInfoInputsToListData_cons]
    generalize IsData.toData i.txInInfoResolved = resolved
    try generalize IsData.toData j.txInInfoResolved = resolved'
    -- Outputs: 0, 1 or 2. With no output there is no output at `out_ix`.
    rcases outputs with _ | ⟨o, _ | ⟨o', _ | ⟨_, _⟩⟩⟩
    · clear hTok hIn hOut hSig hMint hVal
      blaster
    case cons.cons.cons => simp at hOut; omega
  -- Replace the parts of each output that the validator does not read.
  all_goals
    simp only [List.map, txInfoOutputsToListData_cons]
    obtain ⟨_, _, _, _, _, _, ho, hc, hd, hr⟩ := tokenOut_toData_view o policy
    rw [ho]
    clear ho
    try
      obtain ⟨_, _, _, _, _, _, ho', hc', hd', hr'⟩ := tokenOut_toData_view o' policy
      rw [ho']
      clear ho'
    -- Tokens: 1 or 2. An empty mint entry breaks `validMintValue`.
    rcases tokens with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩⟩
    · cases hMint
    case cons.cons.cons => simp at hTok; omega
  -- Signatories: 0, 1 or 2.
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

