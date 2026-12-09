import Formal.Universal.TxModels.Tests.FieldlessActions.Select
import Formal.Universal.Properties.Tests.TwoActions.Prepare
import Formal.Universal.Support.Execution

namespace Formal.Universal.TxModels.Tests.FieldlessActions

open Lean CardanoLedgerApi.V3 Formal.Universal.Workflow
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.CekMachine (initialState applyParams)
open PlutusCore.UPLC.ScriptEncoding.Internal (singleCborEncodedScriptFromHex? hexStringToString)
open Formal.Universal.Support (runFor)

private def bytes (size value : Nat) : ByteString := ⟨String.mk (List.replicate size (Char.ofNat value))⟩

private def sample : TxM010.Leaves := {
  owner := bytes 28 1, signer := bytes 28 1, recipient := bytes 28 3
  prevTx := bytes 32 4, txId := bytes 32 5, inputAda := 3000000, fee := 200000, validFrom := 0 }

private def expectRefusal {α : Type} (result : Except String α) (reason : String) : IO Unit :=
  match result with
  | .error msg => unless msg == reason do throw (IO.userError s!"expected '{reason}', got '{msg}'")
  | .ok _ => throw (IO.userError s!"expected refusal: {reason}")

private inductive Expected where
  | unit
  | error
  | needsFields (count : Nat)
  deriving BEq

private def checkTarget (path selector pinnedHash : String) (baseline : Bool)
    (cases : List (String × Nat × Expected)) : IO TargetDescription := do
  let target := (← IO.ofExcept ((← Input.read path selector).mapError toString)).target
  unless (Preparation.Compatibility.check target TxM009.inputs).isOk == baseline do
    throw (IO.userError s!"unexpected baseline on {selector}")
  let hex ← IO.ofExcept (Preparation.Program.scriptHashHex target.compiledCode)
  let some raw := hexStringToString hex.data [] | throw (IO.userError "invalid script hash")
  let hash : ByteString := ⟨String.mk raw⟩
  let some spend := target.handlers.find? (·.purpose == some .spend) | throw (IO.userError "missing spend")
  unless hex == pinnedHash && spend.declaredHash == some hex do throw (IO.userError "fixture hash mismatch")
  let .Program _ body ← IO.ofExcept (singleCborEncodedScriptFromHex? target.compiledCode)
  let some red := spend.redeemer | throw (IO.userError "missing spending redeemer")
  let actions ← IO.ofExcept (declaredActions target.definitions red.schema)
  unless actions.size == cases.length && actions.all (fun a => cases.any (fun (name, tag, _) =>
      name == a.name && tag == a.tag)) do throw (IO.userError s!"unexpected action inventory on {selector}")
  for (name, expectedTag, expected) in cases do
    if let .needsFields n := expected then
      expectRefusal (select target name) s!"action '{name}' requires {n} field(s)"
      IO.println s!"{selector}.{name} (tag {expectedTag}): skipped; {n} field(s) required"
      continue
    let tag ← IO.ofExcept (select target name)
    unless tag == expectedTag do throw (IO.userError s!"wrong tag for {name}")
    let ctx := Formal.Universal.Properties.Tests.TwoActions.context hash tag sample
    let some own := findOwnInput ctx | throw (IO.userError "own input missing")
    let red := PlutusCore.Data.Data.Constr tag []
    unless validScriptContext ctx && own.txInInfoResolved.txOutAddress.addressCredential == .ScriptCredential hash &&
        ctx.scriptContextRedeemer == red && ctx.scriptContextTxInfo.txInfoRedeemers ==
          [(.Spending own.txInInfoOutRef, red)] do throw (IO.userError s!"invalid witness for {name}")
    let observed ← match runFor (initialState (applyParams body [toTerm ctx])) 1000000 with
      | some (.Halt (.VCon .Unit)) => pure Expected.unit
      | some .Error => pure Expected.error
      | _ => throw (IO.userError s!"{name} exhausted fuel or returned an unexpected value")
    unless observed == expected do throw (IO.userError s!"unexpected execution for {name}")
    IO.println s!"{selector}.{name} (tag {tag}): model-valid; {if observed == .unit then "unit" else "error"}"
  return target

private def checkPanel : IO Unit := do
  let fixture := "Formal/Universal/TxModels/Tests/FieldlessActions/blueprint.json"
  let outputs ← checkTarget fixture "output_count" "9af0c78324f87f4d1582fb16d6b2332511fb7c886dd29067af0ef75c"
    false [("Single", 0, .unit), ("Split", 1, .error)]
  let _ ← checkTarget fixture "fee_limit" "e706cbcd31a1e53c3f18bc8e59ad2a56eac06e14549f1729efa4dc04"
    false [("AtMost", 0, .needsFields 1), ("Pay", 1, .unit)]
  expectRefusal (select outputs "Absent") "undeclared action 'Absent'"
  let missing := outputs.handlers.map fun h => { h with datum := none }
  expectRefusal (select { outputs with handlers := missing } "Single") "spending datum schema is missing"
  let param : ArgumentDescription := ⟨Json.mkObj [], none, none⟩
  expectRefusal (select { outputs with parameters := some #[param] } "Single") "parameterized targets are unsupported"
  let _ ← checkTarget "Formal/Universal/Properties/Tests/TwoActions/blueprint.json" "action_gate"
    "0a58caf3c321f5e46ce2283bee6a23eb83823bc009cf53b6a2bf857f" false [("Allow", 0, .unit), ("Deny", 1, .error)]
  let _ ← checkTarget "Formal/Universal/Workflow/Tests/UP012/Inputs/reusable.json" "controller_gate"
    "29f04fa6e54c2c0cb02b8ce6bc044dd22f7dae9e3196f1cb7b7c1b0f" true [("Withdraw", 0, .unit)]
  let branch := Json.mkObj [("title", "A"), ("dataType", "constructor"), ("index", 0), ("fields", Json.arr #[])]
  let duplicate := Json.mkObj [("anyOf", Json.arr #[branch, branch.setObjVal! "title" "B"])]
  expectRefusal (declaredActions none duplicate) "empty action name or ambiguous action declaration"
  expectRefusal (declaredActions none (duplicate.setObjVal! "allOf" (Json.arr #[]))) "unsupported schema keyword 'allOf'"
  let constrainedRef := Json.mkObj [("$ref", "#/definitions/X"), ("anyOf", Json.arr #[branch])]
  expectRefusal (declaredActions none constrainedRef) "unsupported schema keyword 'anyOf'"
  IO.println "Fieldless-action controls passed."

#eval checkPanel

end Formal.Universal.TxModels.Tests.FieldlessActions
