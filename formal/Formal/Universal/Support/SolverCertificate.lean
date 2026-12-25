import Blaster
import PlutusCore.UPLC

namespace Formal.Universal.Support

open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open PlutusCore.UPLC.Term (Program)

def noRawUnit (program : Program) (fuel : Nat) : Prop :=
  ∀ d : PlutusCore.Data.Data, cekExecuteProgram program [.Const (.Data d)] fuel ≠ .Halt (.VCon .Unit)

open Lean Elab Tactic Meta in
/-- Some nested tactics report an error and return control to the caller.
    Accept a reduction only if elaboration was clean and the sole remaining
    goal is the requested truth value. A miss restores the original state. -/
def tryReduction (attempt : Syntax) (expected : Name) : TacticM Bool := do
  let before ← saveState
  let solved ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
    evalTactic attempt
    if (← getThe Core.State).messages.hasErrors then throwError "invalid reduction"
    let [goal] ← getUnsolvedGoals | throwError "unfinished reduction"
    unless ← isDefEq (← goal.getType) (mkConst expected) do throwError "unexpected residual"
  unless solved do before.restore
  return solved

open Lean Elab Tactic Meta in
/-- Try an auxiliary proof that leaves exactly the expected residual. Its solver
    messages are kept distinct from the verdict for the original declaration.
    An unsuccessful attempt restores the goal and diagnostics. -/
def trySolverCertificate (attempt : Syntax) (expected : Name) (label : String) : TacticM Bool := do
  let before ← saveState
  let messages := (← getThe Core.State).messages
  modifyThe Core.State fun s => {s with messages := {}}
  let checked ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
    evalTactic attempt
    let [remaining] ← getUnsolvedGoals | throwError "incomplete auxiliary proof"
    unless ← isDefEq (← remaining.getType) (mkConst expected) do
      throwError "incomplete auxiliary proof"
  let auxiliary := (← getThe Core.State).messages
  let mut valid := false
  let mut clean := !auxiliary.hasErrors
  for m in auxiliary.toList do
    let text ← m.data.toString
    if m.severity == .information && text == "✅ Valid" then valid := true
    else unless m.severity == .warning && text.startsWith "declaration uses 'blasterProven'" do clean := false
  if !(checked && clean && valid) then
    before.restore
    return false
  modifyThe Core.State fun s => {s with messages}
  for m in auxiliary.toList do
    if m.severity == .warning then logWarning m!"{label}: {m.data}"
    else logInfo m!"{label}: {m.data}"
  return true

end Formal.Universal.Support
