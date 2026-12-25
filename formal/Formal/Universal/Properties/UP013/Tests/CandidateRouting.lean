import Formal.Universal.Properties.UP013.WitnessSearch

namespace Formal.Universal.Properties.UP013.Tests.CandidateRouting

open CardanoLedgerApi.V3 (ScriptContext validScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.Term (Program Term)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open TxModels.TxM016 (Leaves candidates spend)
open Support (rejectedWithin)

private def baseline := spend "hash" (candidates[0]'(by decide))

-- Return unit only for the original serialized context.
private def exactOriginal : Program :=
  let eq : Term := .Apply (.Apply (.Builtin .EqualsData) (.Var "ctx")) (toTerm baseline)
  let select : Term := .Apply (.Force (.Builtin .IfThenElse)) eq
  .Program (.Version 1 1 0) (.Lam "ctx" (.Apply (.Apply select (.Const .Unit)) (.Const (.Integer 0))))

private def accepts (fuel : Nat) (c : ScriptContext) : Prop :=
  cekExecuteProgram exactOriginal [toTerm c] fuel = .Halt (.VCon .Unit)

private def rejects (fuel : Nat) (c : ScriptContext) : Prop :=
  rejectedWithin exactOriginal [toTerm c] fuel

-- The failed mutation proof must leave the original universal goal for the solver.
/--
info: UP-013 shared skipped nonacceptance proof: native candidate 0 reaches unit on the original context
---
info: UP-013 shared searching the original full model
---
info: ✅ Valid
-/
#guard_msgs (info, error) in
example : statement validScriptContext (accepts 50) (rejects 50) (fun _ : Leaves => baseline) := by
  unfold statement
  verifyUP013

-- The same original cannot reach unit at zero fuel. Vacuity must remain available.
/--
info: UP-013 auxiliary nonacceptance proof: ✅ Valid
---
info: UP-013 shared proved no serialized input can reach unit
---
info: ✅ Valid
-/
#guard_msgs (info, error) in
example : statement validScriptContext (accepts 0) (rejects 0) (fun _ : Leaves => baseline) := by
  unfold statement
  verifyUP013

-- A nested tactic may leave the expected residual while reporting an
-- error. That attempt must not survive or contaminate the fallback.
open Lean Elab Tactic in
elab "checkFailedReduction" : tactic => do
  let original ← getGoals
  let failed ← `(tactic| (apply id; run_tac Lean.logError "failed auxiliary proof"))
  if ← checkedResidual failed ``True then throwError "accepted an erroneous proof"
  unless original == (← getGoals) do throwError "changed the original goal"

#guard_msgs in
example : True := by
  checkFailedReduction
  trivial

end Formal.Universal.Properties.UP013.Tests.CandidateRouting
