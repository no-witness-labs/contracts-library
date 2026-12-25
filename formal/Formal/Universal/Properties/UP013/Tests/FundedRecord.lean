import Formal.Universal.Properties.UP013.TimedRange

namespace Formal.Universal.Properties.UP013.Tests.FundedRecord

open CardanoLedgerApi.V3 (ScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open Support (rejectedWithin)

abbrev spend := TxModels.TxM024.spend ⟨String.mk (List.replicate 28 's')⟩

-- Force the search past the common examples and the single-input records.
private def valid (ctx : ScriptContext) : Bool :=
  ctx.scriptContextTxInfo.txInfoInputs.length == 2 &&
    match ctx.scriptContextRedeemer with
    | .Constr tag [] => tag == 41
    | _ => false

def program : Program := .Program (.Version 1 1 0) (.Lam "ctx" (.Const .Unit))

private def accepts (ctx : ScriptContext) : Prop :=
  cekExecuteProgram program [toTerm ctx] 1000000 = .Halt (.VCon .Unit)

/--
info: UP-013 funded record applicability: ✅ Valid
---
info: ✅ Valid
-/
#guard_msgs (info, error) in
example : applicability valid accepts (spend .timed) := by
  unfold applicability
  verifyTimedRange 6 4 0 2 0 0 17 41

-- Check the actual edit on an independent, concrete instance of the same layout.
example : ¬ statement valid accepts
    (fun c => rejectedWithin program [toTerm c] 1000000) (spend .timed) := by
  let p := SpendingSearch.funded 6 [some 0, none, some 1, some 2] ⟨3000000, 7, 41⟩
  exact acceptedUnbounded_refutes program 1000000 _ _ p rfl rfl rfl rfl

-- The record now qualifies only before the edit. Restore the original
-- goal so that the separate two-payment search can use a zero fee.
private def validBefore (ctx : ScriptContext) : Bool :=
  (valid ctx && decide (ctx.scriptContextTxInfo.txInfoValidRange ≠ rangeAlways)) ||
    ctx.scriptContextTxInfo.txInfoFee == 0

/--
info: UP-013 auxiliary payment proof: ✅ Valid
---
info: UP-013 timed proved applicability on symbolic payments
---
info: ✅ Valid
-/
#guard_msgs (info, error) in
example : applicability validBefore accepts (spend .timed) := by
  unfold applicability
  verifyTimedRange 6 4 0 2 0 0 17 41

end Formal.Universal.Properties.UP013.Tests.FundedRecord
