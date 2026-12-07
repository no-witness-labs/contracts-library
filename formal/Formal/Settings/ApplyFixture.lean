import Lean.Data.Json
import Formal.Settings.Spec
import PlutusCore.Crypto.Hash
import PlutusCore.UPLC.ScriptEncoding

namespace Formal.Settings.ApplyFixture

open Lean (Json)
open CardanoLedgerApi.IsData.Class (IsData toTerm)
open CardanoLedgerApi.V1.Time (after)
open CardanoLedgerApi.V1.Value (lovelaceValue singleton)
open CardanoLedgerApi.V3
open Formal.Settings.Spec
open PlutusCore.ByteString (ByteString)
open PlutusCore.Crypto.Hash (blake2b_224)
open PlutusCore.Data (Data)
open PlutusCore.UPLC.CekMachine (State applyParams initialState step)
open PlutusCore.UPLC.ScriptEncoding.Internal (hexStringToString singleCborEncodedScriptFromHex?)
open PlutusCore.UPLC.Term (Program)

private def repeatedByte (count byte : Nat) : ByteString :=
  ⟨String.mk (List.replicate count (Char.ofNat byte))⟩

def parameters : Params :=
  { seedUtxo := ⟨repeatedByte 32 0x11, 0⟩
    proposeAuth := .PubKeyCredential (repeatedByte 28 0x22)
    applyAuth := .PubKeyCredential (repeatedByte 28 0x33)
    applyDelay := 60000
    tokenName := "SET"
    validateDatum := validateAny }

/-- Policy ID of the reference script with the five fixture parameters applied. -/
def policyHex : String :=
  "ae4064b5ae1f7d6b5faad14cd5195283aa10d6f8b2d303c0121227fb"

/-- Bound on CEK steps for each control. -/
def fuel : Nat := 100000

/-- Synthetic Plutus V3 context with one Settings input and one fee input.
The continuation is at output zero and the change goes to the applier. -/
def context (policy : ScriptHash) (deadline lowerBound : Int) (pending promoted : Data) :
    ScriptContext :=
  let applier := repeatedByte 28 0x33
  let ownRef : TxOutRef := ⟨repeatedByte 32 0x44, 0⟩
  let feeRef : TxOutRef := ⟨repeatedByte 32 0x55, 0⟩
  let inputDatum := datumData ⟨.I 0, some pending, some deadline⟩
  let spent : TxOut :=
    ⟨⟨.ScriptCredential policy, none⟩,
      lovelaceValue 4000000 ++ singleton policy parameters.tokenName 1,
      .OutputDatum inputDatum, none⟩
  let feeInput : TxOut :=
    ⟨⟨.PubKeyCredential applier, none⟩, lovelaceValue 5000000, .NoOutputDatum, none⟩
  let continuation := { spent with txOutDatum := .OutputDatum (datumData ⟨promoted, none, none⟩) }
  let change := { feeInput with txOutValue := lovelaceValue 4800000 }
  let redeemer := spendRedeemerData (.apply 0)
  { scriptContextTxInfo :=
      { txInfoInputs := [⟨ownRef, spent⟩, ⟨feeRef, feeInput⟩]
        txInfoReferenceInputs := []
        txInfoOutputs := [continuation, change]
        txInfoFee := 200000
        txInfoMint := []
        txInfoTxCerts := []
        txInfoWdrl := []
        txInfoValidRange := IsData.toData (after lowerBound)
        txInfoSignatories := [applier]
        txInfoRedeemers := [(.Spending ownRef, redeemer)]
        txInfoData := []
        txInfoId := repeatedByte 32 0x66
        txInfoVotes := []
        txInfoProposalProcedures := []
        txInfoCurrentTreasuryAmount := .Constr 1 []
        txInfoTreasuryDonation := .Constr 1 [] }
    scriptContextRedeemer := redeemer
    scriptContextScriptInfo := .SpendingScript ownRef (some inputDatum) }

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def fromHex (hex : String) : IO ByteString := do
  let some bytes := hexStringToString hex.toList []
    | throw (IO.userError "Invalid fixture hex")
  pure ⟨String.mk bytes⟩

private def loadScript : IO Program := do
  let metadata ← IO.ofExcept (Json.parse (← IO.FS.readFile "Formal/Settings/validator-metadata.json"))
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

/-- Exhaustion leaves the evaluator without a terminal result. -/
private def runFor : State → Nat → Option State
  | .Halt value, _ => some (.Halt value)
  | .Error, _ => some .Error
  | _, 0 => none
  | state, steps + 1 => runFor (step default state) steps

def check : IO Unit := do
  let .Program _ body ← loadScript
  let policy ← fromHex policyHex
  let paramData := paramsData parameters
  let expectedParams : List Data :=
    [ .Constr 0 [.B (repeatedByte 32 0x11), .I 0]
    , .Constr 0 [.B (repeatedByte 28 0x22)]
    , .Constr 0 [.B (repeatedByte 28 0x33)]
    , .I 60000
    , .B "SET" ]
  require (paramData == expectedParams) "Fixture parameter encoding changed"
  let script := applyParams body (paramData.map toTerm)
  let deadline := 1700000000000
  let pending : Data := .Constr 7 [.I 42, .List [.B "settings"]]
  let cases :=
    [ ("Apply at the deadline", context policy deadline deadline pending pending, true)
    , ("Apply one second early", context policy deadline (deadline - 1000) pending pending, false)
    , ("Apply with the wrong continuation datum", context policy deadline deadline pending (.I 0), false) ]
  for (label, ctx, expected) in cases do
    let state := initialState (applyParams script [toTerm ctx])
    let accepted ← match runFor state fuel with
      | some (.Halt (.VCon .Unit)) => pure true
      | some .Error => pure false
      | some _ => throw (IO.userError s!"{label}: unexpected evaluator result")
      | none => throw (IO.userError s!"{label}: exceeded {fuel} CEK steps")
    require (accepted == expected) s!"{label}: unexpected compiled result"
    require (specAccepts parameters ctx == expected) s!"{label}: unexpected model result"
    IO.println s!"{label}: {if accepted then "accepted" else "rejected"}"

end Formal.Settings.ApplyFixture

def main : IO Unit := Formal.Settings.ApplyFixture.check
