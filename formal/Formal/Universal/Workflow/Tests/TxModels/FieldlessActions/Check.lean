import Formal.Universal.Workflow.Tests.TxModels.FieldlessActions.Select
import Formal.Universal.Properties.Tests.TwoActions.Prepare
import Formal.Universal.Workflow.Tests.TxModels.CompiledFixture

namespace Formal.Universal.Workflow.Tests.TxModels.FieldlessActions

open Formal.Universal.TxModels

open Lean CardanoLedgerApi.V3 Formal.Universal.Workflow
open CompiledFixture (bytes)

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
  let fixture ← CompiledFixture.load path selector pinnedHash
  let target := fixture.target
  unless (Preparation.Compatibility.check target TxM009.inputs).isOk == baseline do
    throw (IO.userError s!"unexpected baseline on {selector}")
  let actions ← IO.ofExcept (declaredActions target.definitions fixture.redeemerSchema)
  unless actions.size == cases.length && actions.all (fun a => cases.any (fun (name, tag, _) =>
      name == a.name && tag == a.tag)) do throw (IO.userError s!"unexpected action inventory on {selector}")
  for (name, expectedTag, expected) in cases do
    if let .needsFields n := expected then
      expectRefusal (select target name) s!"action '{name}' requires {n} field(s)"
      IO.println s!"{selector}.{name} (tag {expectedTag}): skipped; {n} field(s) required"
      continue
    let tag ← IO.ofExcept (select target name)
    unless tag == expectedTag do throw (IO.userError s!"wrong tag for {name}")
    let ctx := Formal.Universal.Properties.Tests.TwoActions.context fixture.hash tag sample
    let some own := findOwnInput ctx | throw (IO.userError "own input missing")
    let red := PlutusCore.Data.Data.Constr tag []
    unless validScriptContext ctx && own.txInInfoResolved.txOutAddress.addressCredential == .ScriptCredential fixture.hash &&
        ctx.scriptContextRedeemer == red && ctx.scriptContextTxInfo.txInfoRedeemers ==
          [(.Spending own.txInInfoOutRef, red)] do throw (IO.userError s!"invalid witness for {name}")
    let expectUnit := expected == .unit
    CompiledFixture.checkExecution name fixture.program ctx expectUnit
    IO.println s!"{selector}.{name} (tag {tag}): model-valid; {if expectUnit then "unit" else "error"}"
  return target

private def checkPanel : IO Unit := do
  let fixture := "Formal/Universal/Workflow/Tests/Projects/action-compatibility/blueprint.json"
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

end Formal.Universal.Workflow.Tests.TxModels.FieldlessActions
