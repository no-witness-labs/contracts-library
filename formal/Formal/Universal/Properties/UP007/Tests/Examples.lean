import Formal.Universal.Properties.UP007.Tests.ContinuationFamilies
import Formal.Universal.Properties.ContinuationCheck

namespace Formal.Universal.Properties.UP007.Tests.Examples

open CardanoLedgerApi.V3 (ScriptContext StakingCredential validScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open TxModels.OutputAcceptance (Case)
open TxModels.TxM021 (context)
open Support (ledgerFuel)
open Support.Continuations
open ContinuationCheck

private def stake : Option StakingCredential := some (.StakingHash (.ScriptCredential (bytes 28 10)))

/-- Replay all five guards, require a real change at the bound script, and
    distinguish explicit rejection from exhaustion on the changed context. -/
private def replay (pin : Case) (ctx : ScriptContext) (expectedCount : Nat) (accepted : Bool) : Bool :=
  let (program, hash) := pin.target
  let unit := fun (c : ScriptContext) => isUnit (cekExecuteProgram program [toTerm c] ledgerFuel)
  let changed := ContinuationFamilies.replaceStake ctx stake
  (ownInput? ctx).any (fun i =>
    i.txInInfoResolved.txOutAddress.addressCredential == .ScriptCredential hash) &&
  ctx.scriptContextTxInfo.txInfoOutputs.countP (isContinuation ctx) == expectedCount &&
  validScriptContext ctx && unit ctx && errors program ledgerFuel (redirectContinuations ctx) &&
  !(firstContinuation? ctx).any (fun o => o.txOutAddress.addressStakingCredential == stake) &&
  changed != ctx && validScriptContext changed &&
  (if accepted then unit changed else errors program ledgerFuel changed)

private def claims (pin : Case) : Bool :=
  let hash := pin.target.2
  replay pin (context hash .claim (claim hash)) 1 true &&
  replay pin (context hash .claimWide (claimWide hash)) 2 true

example : claims .referenceCancel = true := by native_decide
example : claims .exampleCancel = true := by native_decide

/-- Keep the same rotation and stake replacement. Only the baseline outputs differ. -/
example :
    let hash := Case.update.target.2
    let single := { rotate with outputs := match rotate.outputs with
      | .two _ _ _ last => .one last
      | other => other }
    replay .update (context hash .rotate rotate) 2 true = true ∧
    replay .update (context hash .rotate single) 1 false = true := by native_decide

end Formal.Universal.Properties.UP007.Tests.Examples
