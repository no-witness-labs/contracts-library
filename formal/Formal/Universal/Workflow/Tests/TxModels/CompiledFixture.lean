import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Preparation.Program
import Formal.Universal.Support.Execution

namespace Formal.Universal.Workflow.Tests.TxModels.CompiledFixture

open Lean CardanoLedgerApi.V3 Formal.Universal.Workflow
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (initialState applyParams)
open PlutusCore.UPLC.ScriptEncoding.Internal (singleCborEncodedScriptFromHex? hexStringToString)

def bytes (length byte : Nat) : ByteString := ⟨String.mk (List.replicate length (Char.ofNat byte))⟩

structure Fixture where
  target : TargetDescription
  redeemerSchema : Json
  hash : ByteString
  program : Program

/-- Bind the test program to the independently pinned hash and its spending blueprint entry. -/
def load (path selector pinnedHash : String) : IO Fixture := do
  let target := (← IO.ofExcept ((← Input.read path selector).mapError toString)).target
  let hex ← IO.ofExcept (Preparation.Program.scriptHashHex target.compiledCode)
  let some raw := hexStringToString hex.data [] | throw (IO.userError s!"{selector}: invalid script hash")
  let some spend := target.handlers.find? (·.purpose == some .spend)
    | throw (IO.userError s!"{selector}: missing spending handler")
  unless hex == pinnedHash && spend.declaredHash == some hex do
    throw (IO.userError s!"{selector}: fixture hash mismatch")
  let some red := spend.redeemer | throw (IO.userError s!"{selector}: missing spending redeemer")
  let program ← IO.ofExcept (singleCborEncodedScriptFromHex? target.compiledCode)
  return ⟨target, red.schema, ⟨String.mk raw⟩, program⟩

/-- Require a unit halt or explicit error at the experiment's one-million-step bound. -/
def checkExecution (label : String) (program : Program) (ctx : ScriptContext) (expectUnit : Bool) : IO Unit := do
  let .Program _ body := program
  let outcome ← match Formal.Universal.Support.runFor (initialState (applyParams body [toTerm ctx])) 1000000 with
    | some (.Halt (.VCon .Unit)) => pure true
    | some .Error => pure false
    | none => throw (IO.userError s!"{label}: CEK step limit reached")
    | _ => throw (IO.userError s!"{label}: unexpected CEK state or return value")
  unless outcome == expectUnit do throw (IO.userError s!"{label}: unexpected compiled outcome")

end Formal.Universal.Workflow.Tests.TxModels.CompiledFixture
