import Formal.Universal.Properties.UP011.Tests.ContinuationFamilies
import Formal.Universal.Properties.SharedContinuation
import Formal.Universal.Properties.Tests.SharedExamples

namespace Formal.Universal.Properties.UP011.Tests.SharedExamples

open CardanoLedgerApi.V3 (Credential validScriptContext)
open Formal.Universal.Properties.Tests.SharedExamples (terminal control)
open SharedContinuation (suggestion)
open ContinuationCheck (bytes)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)

private def replay (name : String) (hash : ByteString) (program : Program)
    (p : TxModels.TxM016.Leaves) (index : Nat) (baseline keyUnit scriptUnit : Bool)
    (original redirect key script : Nat) : IO Unit := do
  let ctx := TxModels.TxM022.context hash .shared p
  let outputs := ctx.scriptContextTxInfo.txInfoOutputs
  let some first := outputs[index]? | throw (IO.userError s!"{name}: missing continuation")
  unless validScriptContext ctx && firstContinuation? ctx == some first &&
      first.txOutAddress.addressCredential == .ScriptCredential hash do
    throw (IO.userError s!"{name}: invalid baseline or wrong first return")
  terminal s!"{name} baseline" program ctx baseline original
  terminal s!"{name} redirect" program (redirectContinuations ctx) false redirect
  for (replacement, accepted, steps) in [(Credential.PubKeyCredential (bytes 28 9), keyUnit, key),
      (Credential.ScriptCredential (bytes 28 9), scriptUnit, script)] do
    let changed := ContinuationFamilies.replacePayment ctx replacement
    let out := { first with txOutAddress := {first.txOutAddress with addressCredential := replacement} }
    unless validScriptContext changed && changed != ctx &&
        !(firstContinuation? ctx).any (fun o => o.txOutAddress.addressCredential == replacement) &&
        changed == Support.Continuations.withOutputs ctx (outputs.set index out) do
      throw (IO.userError s!"{name}: unexpected payment change")
    terminal s!"{name} replacement" program changed accepted steps

/-- A rejected key replacement does not decide the script replacement or
    the two-return case. The key-first datum control fails its baseline. -/
def run : IO Unit := do
  let dest := TxModels.SpendingShape.Destination.continuation suggestion.datum
  let two := { suggestion with outputs := .two dest 2000000 0 dest }
  let keyFirst := { suggestion with outputs := .two (.key (bytes 28 3)) 2000000 0 dest }
  let (h, p) ← control "UP010" "output_dependent" "c988dd668151710cdb060a1509185ab5301a7ec151a7373dcbc00b2d"
  replay "script single" h p suggestion 0 true false true 309 338 338 309
  replay "script double" h p two 0 true true true 309 441 412 309
  replay "script second" h p keyFirst 1 true false true 412 441 441 412
  let (h, p) ← control "UP011" "ignore_address" "7d046e6d518c52d03749ee90e7284e38833ac98631f453d997b4a3d8"
  replay "datum single" h p suggestion 0 true true true 267 254 267 267
  replay "datum double" h p two 0 true true true 267 254 267 267
  replay "datum second" h p keyFirst 1 false false false 254 254 254 254

end Formal.Universal.Properties.UP011.Tests.SharedExamples
