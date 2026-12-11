import Formal.Universal.Properties.UP000.Definition
import Formal.Universal.Properties.UP000.WitnessSearch

namespace Formal.Universal.Properties.UP000.Tests.WitnessSearch

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.UPLC.CekMachine (State)
open Formal.Universal.TxModels.TxM016 (Leaves candidates spend)

/-- Vary only the fee to exercise the solver fallback on a small input domain. -/
private def byFee (p : Leaves) : ScriptContext :=
  spend "hash" { candidates[0]'(by decide) with fee := p.fee }

/-- Synthetic acceptance succeeds exactly at zero fee. -/
private def feeResult (ctx : ScriptContext) : State :=
  if ctx.scriptContextTxInfo.txInfoFee == 0 then .Halt (.VCon .Unit) else .Error

example : candidates.all (fun p => (byFee p).scriptContextTxInfo.txInfoFee != 0) := by
  native_decide

/-- All suggestions miss, but another leaf satisfies the original existential. -/
example : statement (fun _ => true) (fun ctx => feeResult ctx = .Halt (.VCon .Unit)) byFee := by
  unfold statement
  verifyUP000

end Formal.Universal.Properties.UP000.Tests.WitnessSearch
