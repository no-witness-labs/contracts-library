import Formal.Universal.Properties.UP000.Definition
import Formal.Universal.Properties.UP000.WitnessSearch

namespace Formal.Universal.Properties.UP000.Tests.WitnessSearch

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.UPLC.CekMachine (State)
open Formal.Universal.TxModels.TxM016 (Leaves candidates spend)

/-- Vary only the fee to exercise the symbolic payment search. -/
private def byFee (p : Leaves) : ScriptContext :=
  spend "hash" { candidates[0]'(by decide) with fee := p.fee }

/-- Synthetic acceptance succeeds exactly at zero fee. -/
private def feeResult (ctx : ScriptContext) : State :=
  if ctx.scriptContextTxInfo.txInfoFee == 0 then .Halt (.VCon .Unit) else .Error

private def syntheticValid (_ : ScriptContext) : Bool := true

private def acceptsZeroFee (ctx : ScriptContext) : Prop :=
  feeResult ctx = .Halt (.VCon .Unit)

example : candidates.all (fun p => (byFee p).scriptContextTxInfo.txInfoFee != 0) := by
  native_decide

-- The route and solver observation belong to this theorem.
/--
info: UP-000 TxM-016 proved existence in the symbolic two-payment search
---
info: ✅ Valid
-/
#guard_msgs (info, error, ordering := sorted) in
example : statement syntheticValid acceptsZeroFee byFee := by
  unfold statement
  verifyUP000

private def unsignedResult (ctx : ScriptContext) : State :=
  if ctx.scriptContextTxInfo.txInfoSignatories.isEmpty then .Halt (.VCon .Unit) else .Error

private def acceptsUnsigned (ctx : ScriptContext) : Prop :=
  unsignedResult ctx = .Halt (.VCon .Unit)

example : candidates.all (fun p => !p.signers.isEmpty) := by native_decide

example (ownAda fee validFrom firstAda : Int) :
    unsignedResult (spend "hash"
      (Formal.Universal.TxModels.TxM016.twoKeyPayments ownAda fee validFrom firstAda)) = .Error := rfl

-- The failed numeric search must leave no falsification or error on the full goal.
/--
info: UP-000 TxM-016 searching the full model
---
info: ✅ Valid
-/
#guard_msgs (info, error, ordering := sorted) in
example : statement syntheticValid acceptsUnsigned (spend "hash") := by
  unfold statement
  verifyUP000

open Lean Elab Tactic Meta
open CardanoLedgerApi.IsData.Class (toTerm)
open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open PlutusCore.UPLC.Term (Program)

private def yes : Program := .Program (.Version 1 1 0) (.Lam "context" (.Const .Unit))
private def accepts (ctx : ScriptContext) : Prop :=
  cekExecuteProgram yes [toTerm ctx] 1000000 = .Halt (.VCon .Unit)
private def unsigned (ctx : ScriptContext) : Bool := ctx.scriptContextTxInfo.txInfoSignatories.isEmpty

theorem rawAcceptance (ctx : ScriptContext) : accepts ctx := by rfl

elab "checkUP000Miss" : tactic => do
  let before ← getGoals
  let statement ← getMainTarget
  if ← tryNoWitness then throwError "failed to detect accepting program"
  unless before == (← getGoals) && statement == (← getMainTarget) do
    throwError "changed original goal"
  logInfo "Rejected the negative shortcut and preserved the exact goal"

/--
info: Rejected the negative shortcut and preserved the exact goal
-/
#guard_msgs (info, error) in
theorem checkedMiss : statement unsigned accepts (spend "hash") := by
  unfold statement
  checkUP000Miss
  exact ⟨{ candidates[0]'(by decide) with signers := [] }, rfl, rawAcceptance _⟩

end Formal.Universal.Properties.UP000.Tests.WitnessSearch
