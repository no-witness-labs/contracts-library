import Formal.Universal.Properties.UP001.PurposeSearch

namespace Formal.Universal.Properties.UP001.Tests.CertificateFallback

open CardanoLedgerApi.V3 (ScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open PlutusCore.UPLC.Term (Program)
open TxModels.TxM017 (ctx)

private def program : Program := .Program (.Version 1 1 0) (.Lam "context" (.Const .Unit))

private def accepts (c : ScriptContext) : Prop :=
  cekExecuteProgram program [toTerm c] 0 = .Halt (.VCon .Unit)

-- Fuel exhaustion satisfies bounded nonacceptance. Neither 512-step probe
-- may certify the zero-fuel claim or leak a counterexample into its observation.
/-- info: ✅ Valid -/
#guard_msgs (info, error) in
example : statement accepts (ctx .mint) := by
  unfold statement
  verifyUP001

end Formal.Universal.Properties.UP001.Tests.CertificateFallback
