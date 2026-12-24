import Lean.Data.Json
import PlutusCore.Crypto.Hash
import PlutusCore.UPLC

/-!
# Pinned Settings validator

The mint and spend endpoints share the Plutus V3 program in the validator metadata.
Apply and Burn specialize it with their own fixed parameters.
-/

namespace Formal.Settings.Script

open Lean (Json)
open PlutusCore.ByteString (ByteString)
open PlutusCore.Crypto.Hash (blake2b_224)
open PlutusCore.Data (Data)
open PlutusCore.UPLC.CekMachine (applyParams)
open PlutusCore.UPLC.ScriptEncoding.Internal (hexStringToString singleCborEncodedScriptFromHex?)
open PlutusCore.UPLC.Term (Program)

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def fromHex (hex : String) : IO ByteString := do
  let some bytes := hexStringToString hex.toList []
    | throw (IO.userError "Invalid fixture hex")
  pure ⟨String.mk bytes⟩

def decodeScript (source : String) : IO Program := do
  let metadata ← IO.ofExcept (Json.parse source)
  for (key, expected) in [
      ("validator_name", "settings"),
      ("source_commit", "edf462893d0b766640fe80b8e1ca6726b3dd1708"),
      ("plutus_version", "v3"),
      ("cbor_format", "single_cbor_hex"),
      ("parameterization_state", "unapplied")] do
    let actual ← IO.ofExcept (metadata.getObjValAs? String key)
    require (actual == expected) s!"Unexpected Settings metadata field: {key}"
  let applied ← IO.ofExcept (metadata.getObjValAs? (Array Json) "applied_parameters")
  require applied.isEmpty "Expected the unapplied Settings script"
  let hex ← IO.ofExcept (metadata.getObjValAs? String "cbor_hex")
  let bytes ← fromHex hex
  let expectedHash ← fromHex "53144f7ba6c636513744648c13e9b737dba21c7b9a1045bbbeb9e12b"
  require (blake2b_224 (ByteString.cons 3 bytes) == expectedHash) "Unexpected Settings script bytes"
  IO.ofExcept (singleCborEncodedScriptFromHex? hex)

/-- Unapplied program decoded from the hash-checked Settings metadata. -/
def referenceScript : Program := by_elab
  return Lean.toExpr (← decodeScript (include_str "validator-metadata.json"))

/-- Synthetic Burn parameters in validator order. `TxBuilder.fixedParams_data`
checks the encoding. String literals here are literal bytes. -/
def fixedParamsData : List Data :=
  [ Data.Constr 0 [Data.B "5eed", Data.I 0],   -- seed_utxo: OutputReference
    Data.Constr 0 [Data.B "b0"],               -- propose_auth: VerificationKey "b0"
    Data.Constr 0 [Data.B "a0"],               -- apply_auth: VerificationKey "a0"
    Data.I 1000,                               -- apply_delay
    Data.B "73657474696e6773" ]                -- settings_token_name

/-- Apply `args` to the program, as `Data` constants, in order. -/
def applyDataParams (prog : Program) (args : List Data) : Program :=
  match prog with
  | .Program v body => .Program v (applyParams body (args.map fun d => .Const (.Data d)))

/-- The compiled spend handler, with the parameters `fixedParamsData`. -/
def spendValidator : Program :=
  applyDataParams referenceScript fixedParamsData

/-- The compiled mint handler, with the parameters `fixedParamsData`. -/
def mintValidator : Program :=
  applyDataParams referenceScript fixedParamsData

end Formal.Settings.Script
