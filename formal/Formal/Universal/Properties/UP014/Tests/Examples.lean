import Formal.Universal.Properties.UP014.Tests.ContinuationFamilies
import Formal.Universal.Properties.ContinuationCheck

namespace Formal.Universal.Properties.UP014.Tests.Examples

open CardanoLedgerApi.V3 (ScriptContext validScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open TxModels.OutputAcceptance (Case)
open TxModels.TxM021 (context)
open Support (ledgerFuel)
open Support.Continuations
open ContinuationCheck

/-- Rotate uses exactly the same empty-list encoding as Claim. -/
private def datum := emptyVestingDatum
  (.PubKeyCredential (bytes 28 9)) (.PubKeyCredential (bytes 28 8)) 0 100 200

/-- Replay all five guards. Only the first continuation's inline datum changes,
    preserving the address, value, other outputs and all remaining fields of the spend. -/
private def replay (pin : Case) (ctx : ScriptContext) (expectedCount : Nat) (accepted : Bool) : Bool := Id.run do
  let (program, hash) := pin.target
  let unit := fun (c : ScriptContext) => isUnit (cekExecuteProgram program [toTerm c] ledgerFuel)
  let some first := firstContinuation? ctx | return false
  let outs := ctx.scriptContextTxInfo.txInfoOutputs
  let replacement := { first with txOutDatum := .OutputDatum datum }
  let changed := replaceDatum ctx datum
  return (ownInput? ctx).any (fun i =>
      i.txInInfoResolved.txOutAddress.addressCredential == .ScriptCredential hash) &&
    outs.countP (isContinuation ctx) == expectedCount && outs.head? == some first &&
    validScriptContext ctx && unit ctx && errors program ledgerFuel (redirectContinuations ctx) &&
    !(firstContinuation? ctx).any (fun o => o.txOutDatum == .OutputDatum datum) &&
    changed != ctx && changed == withOutputs ctx (replacement :: outs.tail) &&
    validScriptContext changed && (if accepted then unit changed else errors program ledgerFuel changed)

private def claims (pin : Case) : Bool :=
  let hash := pin.target.2
  replay pin (context hash .claim (claim hash)) 1 false &&
  replay pin (context hash .claimWide (claimWide hash)) 2 true

example : claims .referenceCancel = true := by native_decide
example : claims .exampleCancel = true := by native_decide

/-- Keep the same rotation and datum replacement. Only the baseline outputs differ. -/
example :
    let hash := Case.update.target.2
    let single := { rotate with outputs := match rotate.outputs with
      | .two _ _ _ last => .one last
      | other => other }
    replay .update (context hash .rotate rotate) 2 true = true ∧
    replay .update (context hash .rotate single) 1 false = true := by native_decide

end Formal.Universal.Properties.UP014.Tests.Examples
