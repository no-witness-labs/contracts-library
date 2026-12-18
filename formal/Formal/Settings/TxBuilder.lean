import CardanoLedgerApi.V3
import Formal.Common
import Formal.Settings.Spec
import Formal.Settings.Script

/-!
# Transaction builders for settings

The connection between the spec and the compiled validator:

- `fixedParams`: the typed parameters of the spec. `fixedParams_data` checks that
  they encode to the `Data` that `Script.lean` applies to the validator.
- `Sound` and `Complete`: agreement between a validator and the spec.
- The transaction shapes the agreement theorems are stated over. Each shape is a
  structure with a field for every part of the transaction the validator reads;
  every other field of the transaction info comes from `rest` and is left
  arbitrary.

This module builds contexts for `Burn`, `Close`, and `Mint`.
-/

namespace Formal.Settings.TxBuilder

open PlutusCore.Data (Data)
open PlutusCore.Integer (Integer)
open PlutusCore.UPLC.Term (Program)
open CardanoLedgerApi.V1.Value (CurrencySymbol TokenName)
open CardanoLedgerApi.V3 (Address OutputDatum PubKeyHash ScriptContext ScriptHash TxInInfo
  TxInfo TxOut TxOutRef)
open Formal.Common (validatorAccepts)
open Formal.Settings.Spec
open Formal.Settings.Script (fixedParamsData)

/-! ## Parameters -/

/-- The fixed parameters of the proofs, for the spec. `validateDatum` is
`validateAny`, the `True` stub of the `settings` validator. -/
def fixedParams : Params where
  seedUtxo      := ⟨"5eed", 0⟩
  proposeAuth   := .PubKeyCredential "b0"
  applyAuth     := .PubKeyCredential "a0"
  applyDelay    := 1000
  tokenName     := "73657474696e6773"
  validateDatum := validateAny

/-- The spec's parameters encode to the `Data` that is applied to the validator. -/
theorem fixedParams_data : paramsData fixedParams = fixedParamsData := rfl

/-! ## Agreement between a validator and the spec -/

/-- Everything `validator` accepts, the spec accepts. -/
def Sound (validator : Program) (ctx : ScriptContext) : Prop :=
  validatorAccepts ctx validator → specAccepts fixedParams ctx = true

/-- Everything the spec accepts, `validator` accepts. -/
def Complete (validator : Program) (ctx : ScriptContext) : Prop :=
  specAccepts fixedParams ctx = true → validatorAccepts ctx validator

/-- `validator` and the spec accept exactly the same transactions. -/
def Agrees (validator : Program) (ctx : ScriptContext) : Prop :=
  Sound validator ctx ∧ Complete validator ctx

/-! ## Values -/

/-- One entry of a value or a mint: the tokens `tokens` (name and quantity) under
the policy `cs`. -/
def assetEntry (cs : CurrencySymbol) (tokens : List (TokenName × Integer)) : Data × Data :=
  (Data.B cs, Data.Map (tokens.map fun t => (Data.B t.1, Data.I t.2)))

/-- An entry with one token, under another policy. -/
structure OtherAsset where
  policy : CurrencySymbol
  name   : TokenName
  qty    : Integer

def OtherAsset.entry (a : OtherAsset) : Data × Data :=
  assetEntry a.policy [(a.name, a.qty)]

/-- A mint: the entries `before`, then the entry under `policy` with the tokens
`tokens`, then the entries `after`. -/
def mintWith (policy : CurrencySymbol) (tokens : List (TokenName × Integer))
    (before after : List OtherAsset) : List (Data × Data) :=
  before.map OtherAsset.entry ++ [assetEntry policy tokens] ++ after.map OtherAsset.entry

/-! ## Spends -/

/-- The Settings UTxO being spent: at the script `sh`, with no staking credential,
holding `value`, with the inline datum `d`. -/
def settingsInput (ref : TxOutRef) (sh : ScriptHash) (value : List (Data × Data))
    (d : SettingsDatum) : TxInInfo :=
  ⟨ref, ⟨⟨.ScriptCredential sh, none⟩, value, .OutputDatum (datumData d), none⟩⟩

/-- A spend of `ownRef` with the datum `d` and the redeemer `r`, on the transaction
info `info`. -/
def spendCtx (info : TxInfo) (ownRef : TxOutRef) (d : SettingsDatum) (r : SpendRedeemer) :
    ScriptContext :=
  { scriptContextTxInfo := info
    scriptContextRedeemer := spendRedeemerData r
    scriptContextScriptInfo := .SpendingScript ownRef (some (datumData d)) }

/-! ## Burn -/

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

/-! ## Close -/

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

/-! ## Outputs -/

/-- An output at any address, with ADA and one other token, any datum and any
reference script. -/
structure TokenOut where
  address   : Address
  ada       : Integer
  policy    : CurrencySymbol
  name      : TokenName
  qty       : Integer
  datum     : OutputDatum
  refScript : Option ScriptHash

def TokenOut.value (o : TokenOut) : List (Data × Data) :=
  [assetEntry "" [("", o.ada)], assetEntry o.policy [(o.name, o.qty)]]

def TokenOut.toTxOut (o : TokenOut) : TxOut :=
  ⟨o.address, o.value, o.datum, o.refScript⟩

/-! ## Mint (launch) -/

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

end Formal.Settings.TxBuilder
