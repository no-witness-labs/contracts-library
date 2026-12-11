import Formal.Universal.Properties.Tests.SpendingActions
import Formal.Universal.Properties.UP012.WitnessSearch

namespace Formal.Universal.Properties.UP012.Tests.SharedActions

open CardanoLedgerApi.V3 (ScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (initialState applyParams)
open Formal.Universal.Support (signatoriesOf withSignatories ledgerFuel runFor)
open Formal.Universal.TxModels.TxM016 (Leaves spend candidates)
open Formal.Universal.Properties.Tests
open SpendingActions (Action)

/-- The canonical mutation and the corresponding change to the leaves give identical contexts. -/
theorem withoutFirstSigner_exact (hash : ByteString) (p : Leaves) :
    withoutFirstSigner (spend hash p) = spend hash { p with signers := p.signers.tail } := rfl

private def checkRemoval (label : String) (hash : ByteString) (action : Action)
    (original : ScriptContext) : IO ScriptContext := do
  let signers := signatoriesOf original
  let changed := withoutFirstSigner original
  SpendingActions.verifyBinding label hash action original
  SpendingActions.verifyBinding label hash action changed
  unless !signers.isEmpty && signatoriesOf changed == signers.tail &&
      withSignatories changed signers == original do
    throw (IO.userError s!"{label}: first-signer removal must preserve all other context fields")
  return changed

private def checkError (label : String) (program : Program) (changed : ScriptContext)
    (firstError : Nat) : IO Unit := do
  let .Program _ body := program
  let start := initialState (applyParams body [toTerm changed])
  let some .Error := runFor start firstError
    | throw (IO.userError s!"{label}: expected explicit error at {firstError}")
  unless (runFor start (firstError - 1)).isNone do
    throw (IO.userError s!"{label}: changed transaction already terminal at {firstError - 1}")
  let some .Error := runFor start ledgerFuel
    | throw (IO.userError s!"{label}: expected explicit error at {ledgerFuel}")

private structure Boundaries where
  before : Nat
  afterRemoval : Nat
  necessaryFirstError : Option Nat

/-- Replay first-signer counterexamples plus corresponding necessary-first controls.
    The two receipt actions have no signer requirement. -/
def run : IO Unit := do
  let limits : List Boundaries := [
    ⟨419, 359, some 328⟩, ⟨2805, 2745, some 736⟩, ⟨1063, 1003, some 560⟩,
    ⟨1199, 1199, none⟩, ⟨1334, 1334, none⟩,
    ⟨1498, 1318, some 1219⟩, ⟨1575, 1395, some 1356⟩, ⟨3209, 2969, some 1528⟩]
  unless limits.length == removalCandidates.length && limits.length == candidates.length do
    throw (IO.userError "unexpected UP-012 action count")
  IO.println "target\taction\tcase\tsigners\taction_tag\toriginal_first_unit\tchanged_first_terminal\tchanged_result\tcek_bound"
  SpendingActions.forEach ((removalCandidates.zip candidates).zip limits)
    fun target hash program action ((p, baseline), b) => do
      let label := s!"{target}/{action.name}"
      let original := spend hash p
      let changed ← checkRemoval label hash action original
      let required := if b.necessaryFirstError.isSome then baseline.signers else []
      unless signatoriesOf changed == required do
        throw (IO.userError s!"{label}: changed signer set differs from the frozen action's required signers")
      SpendingActions.verifyUnit label program {action with firstUnit := b.before} original
      SpendingActions.verifyUnit label program {action with firstUnit := b.afterRemoval} changed
      IO.println s!"{target}\t{action.name}\tredundant-first\t{p.signers.length}\t{action.tag}\t{b.before}\t{b.afterRemoval}\tunit\t{ledgerFuel}"
      if let some firstError := b.necessaryFirstError then
        let control := spend hash baseline
        let removed ← checkRemoval label hash action control
        SpendingActions.verifyUnit label program action control
        checkError label program removed firstError
        IO.println s!"{target}\t{action.name}\tnecessary-first\t{baseline.signers.length}\t{action.tag}\t{action.firstUnit}\t{firstError}\terror\t{ledgerFuel}"

end Formal.Universal.Properties.UP012.Tests.SharedActions
