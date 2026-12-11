import Formal.Universal.Properties.Tests.SpendingActions
import Formal.Universal.Properties.UP013.Definition
import Formal.Universal.TxModels.Definitions.TxM016

namespace Formal.Universal.Properties.UP013.Tests.SharedActions

open CardanoLedgerApi.V3 (ScriptContext)
open CardanoLedgerApi.IsData.Class (IsData toTerm)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (initialState applyParams)
open Formal.Universal.Properties.Tests.SpendingActions (forEach verifyBinding verifyUnit)
open Formal.Universal.Support (ledgerFuel runFor)
open Formal.Universal.TxModels.TxM016 (spend candidates)

private def verifyError (label : String) (program : Program) (c : ScriptContext) (first : Nat) : IO Unit := do
  let .Program _ body := program
  let start := initialState (applyParams body [toTerm c])
  unless (runFor start (first - 1)).isNone do
    throw (IO.userError s!"{label}: changed case already terminal at {first - 1}")
  let some .Error := runFor start first | throw (IO.userError s!"{label}: expected CEK error at {first}")
  let some .Error := runFor start ledgerFuel | throw (IO.userError s!"{label}: expected CEK error at {ledgerFuel}")

/-- Replay all eight UP-000 accepted baselines after replacing only the validity range.
    Six accepted changes falsify UP-013. Claim and Cancel each supply one rejecting example. -/
def run : IO Unit := do
  let changedErrors : List (Option Nat) := [none, some 920, some 933, none, none, none, none, none]
  unless changedErrors.length == candidates.length do throw (IO.userError "unexpected UP-013 action count")
  IO.println "target\taction\ttag\tarity\toriginal_first_unit\tchanged_first_terminal\tchanged_result\tcek_bound"
  forEach (candidates.zip changedErrors) fun target hash program action (p, firstError) => do
    let label := s!"{target}/{action.name}"
    let original := spend hash p
    let before := original.scriptContextTxInfo.txInfoValidRange
    let changed := withRange original rangeAlways
    verifyBinding label hash action original
    verifyBinding label hash action changed
    unless before == IsData.toData (CardanoLedgerApi.V1.Time.after p.validFrom) &&
        before != rangeAlways && changed.scriptContextTxInfo.txInfoValidRange == rangeAlways &&
        withRange changed before == original do
      throw (IO.userError s!"{label}: expected a genuine range-only replacement")
    verifyUnit label program action original
    let (step, outcome) ← match firstError with
      | some first => do
        verifyError label program changed first
        pure (first, "error")
      | none => do
        verifyUnit label program action changed
        pure (action.firstUnit, "unit")
    IO.println s!"{target}\t{action.name}\t{action.tag}\t{action.arity}\t{action.firstUnit}\t{step}\t{outcome}\t{ledgerFuel}"

end Formal.Universal.Properties.UP013.Tests.SharedActions
