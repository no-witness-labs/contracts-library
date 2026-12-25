import Formal.Universal.Support.Execution
import Formal.Universal.TxModels.Definitions.TxM022
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Preparation.Program

namespace Formal.Universal.Properties.Tests.SharedExamples

open CardanoLedgerApi.V3 (ScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (initialState applyParams)
open PlutusCore.UPLC.ScriptEncoding.Internal (hexStringToString singleCborEncodedScriptFromHex?)
open Support (ledgerFuel runFor)

/-- Check the first terminal step, its predecessor and the registered bound. -/
def terminal (label : String) (program : Program) (ctx : ScriptContext)
    (accepted : Bool) (first : Nat) : IO Unit := do
  let .Program _ body := program
  let start := initialState (applyParams body [toTerm ctx])
  unless (runFor start (first - 1)).isNone do
    throw (IO.userError s!"{label}: already terminal before {first}")
  for fuel in [first, ledgerFuel] do
    match runFor start fuel, accepted with
    | some (.Halt (.VCon .Unit)), true | some .Error, false => pure ()
    | _, _ => throw (IO.userError s!"{label}: unexpected CEK result at {fuel}")

def control (fixture name expectedHash : String) : IO (ByteString × Program) := do
  let path := s!"Formal/Universal/Properties/{fixture}/Tests/Standalone/Inputs/control.json"
  let input ← IO.ofExcept ((← Workflow.Input.read path s!"{name}.{name}").mapError toString)
  let digest ← IO.ofExcept (Workflow.Preparation.Program.scriptHashHex input.target.compiledCode)
  let [handler] := input.target.handlers.toList.filter (·.purpose == some .spend)
    | throw (IO.userError s!"{name}: expected one spending handler")
  unless input.target.plutusVersion == "v3" && (input.target.parameters.getD #[]).isEmpty &&
      digest == expectedHash && handler.declaredHash == some digest do
    throw (IO.userError s!"{name}: unexpected script hash")
  let some octets := hexStringToString digest.data []
    | throw (IO.userError s!"{name}: invalid script hash")
  let hash : ByteString := ⟨String.mk octets⟩
  let program ← IO.ofExcept (singleCborEncodedScriptFromHex? input.target.compiledCode)
  return (hash, program)

end Formal.Universal.Properties.Tests.SharedExamples
