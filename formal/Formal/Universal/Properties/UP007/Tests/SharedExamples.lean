import Formal.Universal.Properties.UP007.Tests.ContinuationFamilies
import Formal.Universal.Properties.SharedContinuation
import Formal.Universal.TxModels.Definitions.TxM022
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Preparation.Program

namespace Formal.Universal.Properties.UP007.Tests.SharedExamples

open CardanoLedgerApi.V3 (ScriptContext StakingCredential validScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (initialState applyParams)
open PlutusCore.UPLC.ScriptEncoding.Internal (hexStringToString singleCborEncodedScriptFromHex?)
open Support (ledgerFuel runFor)
open Support.Continuations

private def terminal (label : String) (program : Program) (ctx : ScriptContext)
    (accepted : Bool) (first : Nat) : IO Unit := do
  let .Program _ body := program
  let start := initialState (applyParams body [toTerm ctx])
  unless (runFor start (first - 1)).isNone do
    throw (IO.userError s!"{label}: already terminal before {first}")
  for fuel in [first, ledgerFuel] do
    match runFor start fuel, accepted with
    | some (.Halt (.VCon .Unit)), true | some .Error, false => pure ()
    | _, _ => throw (IO.userError s!"{label}: unexpected CEK result at {fuel}")

private def replay (fixture name expectedHash : String) (accepted : Bool)
    (original redirect mutation : Nat) : IO Unit := do
  let path := s!"Formal/Universal/Properties/{fixture}/Tests/Standalone/Inputs/control.json"
  let input ← IO.ofExcept ((← Workflow.Input.read path s!"{name}.{name}").mapError toString)
  let digest ← IO.ofExcept (Workflow.Preparation.Program.scriptHashHex input.target.compiledCode)
  let [handler] := input.target.handlers.toList.filter (·.purpose == some .spend)
    | throw (IO.userError s!"{name}: expected one spending handler")
  unless input.target.plutusVersion == "v3" && (input.target.parameters.getD #[]).isEmpty &&
      digest == expectedHash && handler.declaredHash == some digest do
    throw (IO.userError s!"{name}: unexpected script hash")
  let some bytes := hexStringToString digest.data []
    | throw (IO.userError s!"{name}: invalid script hash")
  let hash : ByteString := ⟨String.mk bytes⟩
  let program ← IO.ofExcept (singleCborEncodedScriptFromHex? input.target.compiledCode)
  let ctx := TxModels.TxM022.context hash .shared SharedContinuation.suggestion
  let stake : Option StakingCredential := some (.StakingHash (.ScriptCredential (ContinuationCheck.bytes 28 10)))
  let changed := ContinuationFamilies.replaceStake ctx stake
  let [out] := ctx.scriptContextTxInfo.txInfoOutputs
    | throw (IO.userError s!"{name}: expected one output")
  let expected := { out with txOutAddress := { out.txOutAddress with addressStakingCredential := stake } }
  unless validScriptContext ctx && validScriptContext changed &&
      out.txOutAddress.addressCredential == .ScriptCredential hash &&
      firstContinuation? ctx == some out && out.txOutAddress.addressStakingCredential != stake &&
      changed != ctx && changed == withOutputs ctx [expected] do
    throw (IO.userError s!"{name}: invalid context, script binding or stake change")
  terminal s!"{name} baseline" program ctx true original
  terminal s!"{name} redirect" program (redirectContinuations ctx) false redirect
  terminal s!"{name} mutation" program changed accepted mutation

/-- The same shared suggestion and stake change reach opposite terminal outcomes. -/
def run : IO Unit := do
  replay "UP007" "stake_control" "d94e30a6868bb280eba4c6479283a5cfd60f78d40698410ed383a590" false 485 411 485
  replay "UP010" "output_dependent" "c988dd668151710cdb060a1509185ab5301a7ec151a7373dcbc00b2d" true 309 338 309

end Formal.Universal.Properties.UP007.Tests.SharedExamples
