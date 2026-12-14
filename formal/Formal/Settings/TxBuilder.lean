import CardanoLedgerApi.V3
import PlutusCore.UPLC
import Formal.Settings.Spec
import Formal.Settings.Script

/-!
# Transaction builders for settings

The connection between the spec and the compiled validator:

- `validatorAccepts`: a validator accepts a script context.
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
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open PlutusCore.UPLC.Utils (isSuccessful)
open CardanoLedgerApi.IsData.Class (toTerm)
open CardanoLedgerApi.V3 (ScriptContext TxInfo)
open Formal.Settings.Spec
open Formal.Settings.Script (fixedParamsData)

/-! ## Running a validator -/

/-- The maximum number of CEK steps for one run. A run that needs more steps does
not count as an acceptance. -/
def stepLimit : Nat := 100000

/-- `validator` accepts `ctx`: run with the context as its argument, it halts
without an error within `stepLimit` steps. -/
def validatorAccepts (ctx : ScriptContext) (validator : Program) : Prop :=
  isSuccessful (cekExecuteProgram validator [toTerm ctx] stepLimit)

/-- `validator` rejects `ctx`. -/
def validatorRejects (ctx : ScriptContext) (validator : Program) : Prop :=
  ¬ validatorAccepts ctx validator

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

/-! ## Burn -/

/-- A burn: the mint endpoint runs as the policy `policy` with the redeemer `Burn`.
The mint has one entry, under `policy`, with the tokens `tokens` (name and
quantity). Everything else comes from `rest`, since burn does not read it. -/
structure BurnTx where
  policy : CurrencySymbol
  tokens : List (TokenName × Integer)
  rest   : TxInfo

/-- The mint of a burn: one entry, under the policy. -/
def BurnTx.mint (tx : BurnTx) : List (Data × Data) :=
  [(Data.B tx.policy, Data.Map (tx.tokens.map fun t => (Data.B t.1, Data.I t.2)))]

def BurnTx.ctx (tx : BurnTx) : ScriptContext :=
  { scriptContextTxInfo := { tx.rest with txInfoMint := tx.mint }
    scriptContextRedeemer := mintRedeemerData .burn
    scriptContextScriptInfo := .MintingScript tx.policy }

end Formal.Settings.TxBuilder
