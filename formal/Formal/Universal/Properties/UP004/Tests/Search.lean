import Formal.Universal.Properties.UP004.WitnessSearch
import Formal.Universal.Properties.Tests.SharedExamples

namespace Formal.Universal.Properties.UP004.Tests.Search

open CardanoLedgerApi.V3 (validScriptContext findOwnInput)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.ScriptEncoding.Internal (hexStringToString singleCborEncodedScriptFromHex?)
open Formal.Universal.Properties.Tests.SharedExamples (control)
open Workflow (TargetDescription)
open TxModels.TxM023 (spend)

/-- The two declared actions differ only in both copies of the redeemer. -/
def actions (target : TargetDescription) : IO Unit := do
  let digest ← IO.ofExcept (Workflow.Preparation.Program.scriptHashHex target.compiledCode)
  unless digest == "0a58caf3c321f5e46ce2283bee6a23eb83823bc009cf53b6a2bf857f" &&
      target.handlers.any (fun h => h.purpose == some .spend && h.declaredHash == some digest) do
    throw (IO.userError "unexpected fieldless action fixture")
  let some raw := hexStringToString digest.data [] | throw (IO.userError "invalid script hash")
  let hash : ByteString := ⟨String.mk raw⟩
  let program ← IO.ofExcept (singleCborEncodedScriptFromHex? target.compiledCode)
  let pair := liftPair (withTag 0, withTag 1)
  let allowed := spend hash pair.1
  let denied := spend hash pair.2
  let some own := findOwnInput allowed | throw (IO.userError "missing own input")
  let purpose : CardanoLedgerApi.V3.ScriptPurpose := .Spending own.txInInfoOutRef
  let expected := {allowed with
    scriptContextRedeemer := .Constr 1 []
    scriptContextTxInfo := { allowed.scriptContextTxInfo with txInfoRedeemers := [(purpose, .Constr 1 [])] }}
  unless validScriptContext allowed && validScriptContext denied && denied == expected &&
      allowed.scriptContextRedeemer == .Constr 0 [] &&
      allowed.scriptContextTxInfo.txInfoRedeemers == [(purpose, .Constr 0 [])] do
    throw (IO.userError "fieldless actions must preserve the spend and both redeemer positions")
  Formal.Universal.Properties.Tests.SharedExamples.terminal "tag 0" program allowed true 326
  Formal.Universal.Properties.Tests.SharedExamples.terminal "tag 1" program denied false 349

/-- A different destination can supply a rejection without changing action. -/
def output : IO Unit := do
  let (hash, program) ← control "UP010" "output_dependent" "c988dd668151710cdb060a1509185ab5301a7ec151a7373dcbc00b2d"
  let before := spend hash (liftPair returnPair).1
  let after := spend hash (liftPair returnPair).2
  let expected := {before with scriptContextTxInfo := {before.scriptContextTxInfo with
    txInfoOutputs := after.scriptContextTxInfo.txInfoOutputs}}
  unless validScriptContext before && validScriptContext after && before != after && after == expected do
    throw (IO.userError "destination example must change only the output list")
  Formal.Universal.Properties.Tests.SharedExamples.terminal "script return" program before true 309
  Formal.Universal.Properties.Tests.SharedExamples.terminal "key payout" program after false 338

end Formal.Universal.Properties.UP004.Tests.Search
