import Formal.Universal.Properties.UP008.Tests.ContinuationFamilies
import Formal.Universal.Properties.ContinuationCheck

namespace Formal.Universal.Properties.UP008.Tests.Examples

open CardanoLedgerApi.V3 (ScriptContext TxOutRef validScriptContext validInputs)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open TxModels.OutputAcceptance (Case)
open TxModels.TxM021 (context)
open TxModels.TxBuilder (toKey ada adaAnd)
open PlutusCore.Data (Data)
open Support (ledgerFuel)
open Support.Continuations
open ContinuationCheck

private def fresh : TxOutRef := ⟨bytes 32 99, 0⟩

/-- Check all four guards and the exact first return. Reusing the spent
    reference instead of the fresh one must fail changed-context validity. -/
private def replay (pin : Case) (ctx : ScriptContext) (expectedCount : Nat) : Bool := Id.run do
  let (program, hash) := pin.target
  let unit := fun (c : ScriptContext) => isUnit (cekExecuteProgram program [toTerm c] ledgerFuel)
  let some own := ownInput? ctx | return false
  let some first := firstContinuation? ctx | return false
  let changed := addJunkFrom ctx fresh 2000000
  let duplicate := addJunkFrom ctx own.txInInfoOutRef 2000000
  let outs := ctx.scriptContextTxInfo.txInfoOutputs
  let junk : Data × Data := (.B lastPolicy, .Map [(.B lastPolicy, .I 1)])
  let funded := { first with txOutValue := List.append first.txOutValue [junk] }
  let expected := { ctx with scriptContextTxInfo := { ctx.scriptContextTxInfo with
    txInfoInputs := ctx.scriptContextTxInfo.txInfoInputs ++
      [⟨fresh, toKey unrelatedKey (adaAnd 2000000 lastPolicy lastPolicy 1)⟩]
    txInfoOutputs := (funded :: outs.tail) ++ [toKey unrelatedKey (ada 2000000)] } }
  return own.txInInfoResolved.txOutAddress.addressCredential == .ScriptCredential hash &&
    outs.countP (isContinuation ctx) == expectedCount && outs.head? == some first &&
    first != funded && changed == expected &&
    validScriptContext ctx && unit ctx && errors program ledgerFuel (redirectContinuations ctx) &&
    validScriptContext changed && unit changed && !validInputs duplicate && !validScriptContext duplicate

private def claims (pin : Case) : Bool :=
  let hash := pin.target.2
  replay pin (context hash .claim (claim hash)) 1 &&
  replay pin (context hash .claimWide (claimWide hash)) 2

example : claims .referenceCancel = true := by native_decide
example : claims .exampleCancel = true := by native_decide

example :
    let hash := Case.update.target.2
    let single := { rotate with outputs := match rotate.outputs with
      | .two _ _ _ last => .one last
      | other => other }
    replay .update (context hash .rotate rotate) 2 = true ∧
    replay .update (context hash .rotate single) 1 = true := by native_decide

end Formal.Universal.Properties.UP008.Tests.Examples
