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

Only the `Burn` shape for now.
-/

namespace Formal.Settings.TxBuilder

open PlutusCore.Data (Data)
open PlutusCore.Integer (Integer)
open PlutusCore.UPLC.Term (Program)
open CardanoLedgerApi.V1.Value (CurrencySymbol TokenName)
open CardanoLedgerApi.V3 (ScriptContext TxInfo)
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
  tx.before.map OtherAsset.entry ++ [assetEntry tx.policy tx.tokens] ++
    tx.after.map OtherAsset.entry

def BurnTx.ctx (tx : BurnTx) : ScriptContext :=
  { scriptContextTxInfo := { tx.rest with txInfoMint := tx.mint }
    scriptContextRedeemer := mintRedeemerData .burn
    scriptContextScriptInfo := .MintingScript tx.policy }

end Formal.Settings.TxBuilder
