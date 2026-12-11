import Formal.Universal.Properties.Tests.SpendingActions
import Formal.Universal.TxModels.Definitions.TxM016

namespace Formal.Universal.Properties.UP000.Tests.ActionWitnesses

open Formal.Universal.Properties.Tests
open Formal.Universal.TxModels.TxM016 (candidates spend)
open Formal.Universal.Support (ledgerFuel)

/-- Each action has its own concrete witness in the same hash-bound family.
    The public UP-000 check asks only for one witness for the selected program. -/
def run : IO Unit := do
  IO.println "target\taction\ttag\tprevious_fuel\tprevious_result\tfirst_unit_fuel\tfirst_result\tregistered_fuel\tregistered_result"
  SpendingActions.forEach candidates fun target hash program action leaves => do
    let ctx := spend hash leaves
    let label := s!"{target}/{action.name}"
    SpendingActions.verifyBinding label hash action ctx
    SpendingActions.verifyUnit label program action ctx
    IO.println s!"{target}\t{action.name}\t{action.tag}\t{action.firstUnit - 1}\texhausted\t{action.firstUnit}\tunit\t{ledgerFuel}\tunit"

end Formal.Universal.Properties.UP000.Tests.ActionWitnesses
