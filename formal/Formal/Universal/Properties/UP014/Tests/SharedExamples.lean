import Formal.Universal.Properties.UP014.Definition
import Formal.Universal.Properties.SharedContinuation
import Formal.Universal.Properties.Tests.SharedExamples

namespace Formal.Universal.Properties.UP014.Tests.SharedExamples

open Formal.Universal.Properties.Tests.SharedExamples (terminal control)
open CardanoLedgerApi.V3 (validScriptContext Credential)
open PlutusCore.UPLC.Term (Program)
open ContinuationCheck (bytes)
open SharedContinuation (suggestion)
open Support.Continuations
open PlutusCore.ByteString (ByteString)
open CardanoLedgerApi.IsData.Class (IsData)
open PlutusCore.Data (Data)

private def replay (tag : String) (hash : ByteString) (prog : Program)
    (p : TxModels.TxM016.Leaves) (idx : Nat) (baseline changedUnit : Bool)
    (original redirected mutation : Nat) : IO Unit := do
  let c1 := Credential.PubKeyCredential (bytes 28 9)
  let c2 := Credential.PubKeyCredential (bytes 28 8)
  let replacement := emptyVestingDatum c1 c2 0 100 200
  let ctx := TxModels.TxM022.context hash .shared p
  let outs := ctx.scriptContextTxInfo.txInfoOutputs
  let some out := outs[idx]? | throw (IO.userError "missing output")
  let changed := replaceDatum ctx replacement
  let redirect := redirectContinuations ctx
  let expected := withOutputs ctx (outs.set idx {out with txOutDatum := .OutputDatum replacement})
  unless replacement == Data.Constr 0 [IsData.toData c1, IsData.toData c2, .List [], .I 0, .I 100, .I 200] &&
      validScriptContext ctx && validScriptContext changed &&
      out.txOutAddress.addressCredential == .ScriptCredential hash &&
      firstContinuation? ctx == some out &&
      !(firstContinuation? ctx).any (fun o => o.txOutDatum == .OutputDatum replacement) &&
      changed == expected && changed != ctx && changed != redirect do
    throw (IO.userError s!"{tag} malformed example")
  terminal (tag ++ " baseline") prog ctx baseline original
  terminal (tag ++ " redirect") prog redirect false redirected
  terminal (tag ++ " datum") prog changed changedUnit mutation

/-- Replay the same six-field replacement on a single return, a staked
    first return with a second match, and a continuation after a key. -/
def run : IO Unit := do
  let one := TxModels.SpendingShape.Destination.continuation suggestion.datum
  let staked := TxModels.SpendingShape.Destination.stakedContinuation suggestion.datum (bytes 28 7)
  let two := { suggestion with outputs := .two staked 2000000 0 one }
  let keyFirst := { suggestion with outputs := .two (.key (bytes 28 3)) 2000000 0 one }
  let (h, p) ← control "UP010" "output_dependent" "c988dd668151710cdb060a1509185ab5301a7ec151a7373dcbc00b2d"
  replay "script single" h p suggestion 0 true true 309 338 309
  replay "script double" h p two 0 true true 309 441 309
  replay "script second" h p keyFirst 1 true true 412 441 412
  let (h, p) ← control "UP014" "continuation_gate" "4acb3c5a1cc296397cc47d74bd21269e2fa7c64264851de8bc89306b"
  replay "gate single" h p suggestion 0 true true 537 537 537
  replay "gate double" h p two 0 true true 537 537 537
  replay "gate second" h p keyFirst 1 false false 537 537 537

end Formal.Universal.Properties.UP014.Tests.SharedExamples
