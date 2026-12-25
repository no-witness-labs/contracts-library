import Formal.Universal.Properties.Tests.SpendingActions
import Formal.Universal.Properties.UP004.WitnessSearch

namespace Formal.Universal.Properties.UP004.Tests.ActionWitnesses

open CardanoLedgerApi.V3 (ScriptContext findOwnInput validScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open Formal.Universal.Properties.Tests
open Formal.Universal.TxModels.TxM016 (Leaves)
open Formal.Universal.TxModels.TxM023 (spend)
open Formal.Universal.Support (ledgerFuel rejectedWithin)

/-- Each positive control is the original frozen acceptance witness for that action. -/
example : rejectionPairs.map Prod.fst = TxModels.TxM016.candidates := rfl

example (hash : ByteString) (pair : Leaves × Leaves) :
    (spend hash (liftPair pair).1, spend hash (liftPair pair).2) =
    (TxModels.TxM016.spend hash pair.1, TxModels.TxM016.spend hash pair.2) := rfl

private def verify (hash : ByteString) (program : Program) (action : SpendingActions.Action)
    (label : String) (pair : Leaves × Leaves) (firstError : Nat) :
    IO (PLift (statement validScriptContext (fun ctx => rejectedWithin program [toTerm ctx] ledgerFuel) (spend hash))) := do
  let pair := liftPair pair
  let accepted := spend hash pair.1
  let rejected := spend hash pair.2
  SpendingActions.verifyBinding label hash action accepted
  SpendingActions.verifyBinding label hash action rejected
  SpendingActions.verifyUnit label program action accepted
  unless accepted != rejected && accepted.scriptContextScriptInfo == rejected.scriptContextScriptInfo &&
      findOwnInput accepted == findOwnInput rejected &&
      accepted.scriptContextRedeemer == rejected.scriptContextRedeemer do
    throw (IO.userError s!"{label}: expected distinct contexts with the same input, spending datum and action")
  let some .Error := terminal program firstError rejected
    | throw (IO.userError s!"{label}: expected explicit CEK error at {firstError}")
  unless (terminal program (firstError - 1) rejected).isNone do
    throw (IO.userError s!"{label}: terminal before {firstError}")
  let some .Error := terminal program ledgerFuel rejected
    | throw (IO.userError s!"{label}: expected explicit CEK error at {ledgerFuel}")
  if hv : validScriptContext rejected = true then
    if hr : isRejection (terminal program ledgerFuel rejected) = true then
      return ⟨pair.2, hv, explicitReject _ _ _ hr⟩
  throw (IO.userError s!"{label}: rejection witness failed the registered predicate")

/-- Reproduce each specialised rejection on the frozen compiled program with TxM-023.
    UP-004 requires a rejected model-valid transaction; these cases also have accepted controls. -/
def run : IO Unit := do
  let firstErrors := [388, 796, 620, 587, 1069, 1219, 1356, 2969]
  unless firstErrors.length == rejectionPairs.length do throw (IO.userError "unexpected UP-004 case count")
  IO.println "target\taction\ttag\tarity\tcontrol_first_unit\tchanged_previous_fuel\tchanged_previous_result\tchanged_first_error\tregistered_fuel\tregistered_result"
  SpendingActions.forEach (rejectionPairs.zip firstErrors) fun target hash program action (pair, firstError) => do
    let _ ← verify hash program action s!"{target}/{action.name}" pair firstError
    IO.println s!"{target}\t{action.name}\t{action.tag}\t{action.arity}\t{action.firstUnit}\t{firstError - 1}\texhausted\t{firstError}\t{ledgerFuel}\terror"

end Formal.Universal.Properties.UP004.Tests.ActionWitnesses
