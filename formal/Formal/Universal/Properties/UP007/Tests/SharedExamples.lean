import Formal.Universal.Properties.UP007.Tests.ContinuationFamilies
import Formal.Universal.Properties.SharedContinuation
import Formal.Universal.Properties.Tests.SharedExamples

namespace Formal.Universal.Properties.UP007.Tests.SharedExamples

open CardanoLedgerApi.V3 (StakingCredential validScriptContext)
open Formal.Universal.Properties.Tests.SharedExamples (terminal control)
open Support.Continuations

private def replay (fixture name expectedHash : String) (accepted : Bool)
    (original redirect mutation : Nat) : IO Unit := do
  let (hash, program) ← control fixture name expectedHash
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
