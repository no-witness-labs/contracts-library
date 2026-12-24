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
- Shared parts of the transaction shapes: value entries (`assetEntry`,
  `OtherAsset`, `mintWith`), the spent Settings UTxO (`settingsInput`,
  `spendCtx`) and outputs (`TokenOut`, `ScriptOut`, `AnyOut`). Each Agreement file defines its
  own shape from these. In each shape, every part of the transaction that the
  validator does not read comes from `rest` and is arbitrary.
- Encoding lemmas that the Agreement proofs use to replace parts of the encoded
  context with unknown values before Blaster runs.
-/

set_option autoImplicit false

namespace Formal.Settings.TxBuilder

open PlutusCore.Data (Data)
open PlutusCore.Integer (Integer)
open PlutusCore.UPLC.Term (Program)
open CardanoLedgerApi.V1.Value (CurrencySymbol TokenName)
open CardanoLedgerApi.V3 (Address OutputDatum PubKeyHash ScriptContext ScriptHash TxInInfo
  TxInfo TxOut TxOutRef)
open CardanoLedgerApi.IsData.Class (IsData)
open CardanoLedgerApi.V2.Contexts (txInfoOutputsToListData)
open CardanoLedgerApi.V3.Contexts (txInfoInputsToListData)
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

/-- An output at a script address with no staking credential, with any inline
datum, holding ADA and one other token, and no reference script. -/
structure ScriptOut where
  scriptHash : ScriptHash
  datum      : Data
  ada        : Integer
  policy     : CurrencySymbol
  name       : TokenName
  qty        : Integer

def ScriptOut.value (o : ScriptOut) : List (Data × Data) :=
  [assetEntry "" [("", o.ada)], assetEntry o.policy [(o.name, o.qty)]]

def ScriptOut.toTxOut (o : ScriptOut) : TxOut :=
  ⟨⟨.ScriptCredential o.scriptHash, none⟩, o.value, .OutputDatum o.datum, none⟩

/-- An output at any address (key or script, any staking credential), with any
inline datum, holding ADA and one other token, and no reference script. -/
structure AnyOut where
  address : Address
  datum   : Data
  ada     : Integer
  policy  : CurrencySymbol
  name    : TokenName
  qty     : Integer

def AnyOut.value (o : AnyOut) : List (Data × Data) :=
  [assetEntry "" [("", o.ada)], assetEntry o.policy [(o.name, o.qty)]]

def AnyOut.toTxOut (o : AnyOut) : TxOut :=
  ⟨o.address, o.value, .OutputDatum o.datum, none⟩

/-! ## Encoding lemmas -/

/-- The encoding of a list of inputs, one input at a time. It shows the encoded
output held by the input as a separate term, so a proof can replace it. -/
theorem txInfoInputsToListData_cons (i : TxInInfo) (xs : List TxInInfo) :
    txInfoInputsToListData (i :: xs) =
      Data.Constr 0 [IsData.toData i.txInInfoOutRef, IsData.toData i.txInInfoResolved]
        :: txInfoInputsToListData xs := rfl

/-- The encoding of a list of outputs, one output at a time. -/
theorem txInfoOutputsToListData_cons (o : TxOut) (xs : List TxOut) :
    txInfoOutputsToListData (o :: xs) = IsData.toData o :: txInfoOutputsToListData xs := rfl

end Formal.Settings.TxBuilder
