import Formal.Universal.Properties.UP008.Definition
import Formal.Universal.Properties.SharedContinuation
import Formal.Universal.Properties.Tests.SharedExamples

namespace Formal.Universal.Properties.UP008.Tests.SharedExamples

open CardanoLedgerApi.V3 (TxOutRef validInputs validScriptContext)
open Formal.Universal.Properties.Tests.SharedExamples (terminal control)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open Support.Continuations
open TxModels.TxBuilder (ada adaAnd toKey)
open SharedContinuation (suggestion)
open ContinuationCheck (bytes)
open PlutusCore.Data (Data)

private def fundingRef : TxOutRef := ⟨bytes 32 99, 0⟩

/-- Check the complete edit independently of the production first-match traversal. -/
private def checkCase (label : String) (program : Program) (hash : ByteString)
    (p : TxModels.TxM016.Leaves) (index count : Nat) (baseline changedUnit : Bool)
    (steps : Nat × Nat × Nat) : IO Unit := do
  let ctx := TxModels.TxM022.context hash .shared p
  let info := ctx.scriptContextTxInfo
  let outs := info.txInfoOutputs
  let some first := outs[index]? | throw (IO.userError s!"{label}: missing output")
  let junk : Data × Data := (.B lastPolicy, .Map [(.B lastPolicy, .I 1)])
  let funded := { first with txOutValue := List.append first.txOutValue [junk] }
  let expected := { ctx with scriptContextTxInfo := { info with
    txInfoInputs := info.txInfoInputs ++
      [⟨fundingRef, toKey unrelatedKey (adaAnd 2000000 lastPolicy lastPolicy 1)⟩]
    txInfoOutputs := outs.set index funded ++ [toKey unrelatedKey (ada 2000000)] } }
  let changed := addJunkFrom ctx fundingRef 2000000
  unless validScriptContext ctx && validScriptContext changed &&
      first.txOutAddress.addressCredential == .ScriptCredential hash &&
      firstContinuation? ctx == some first && outs.countP (isContinuation ctx) == count &&
      funded != first && changed == expected do
    throw (IO.userError s!"{label}: unexpected continuation or funding edit")
  let (original, redirect, mutation) := steps
  terminal s!"{label} baseline" program ctx baseline original
  terminal s!"{label} redirect" program (redirectContinuations ctx) false redirect
  -- Only a unit baseline with a rejected redirect witnesses applicability.
  terminal s!"{label} mutation" program changed changedUnit mutation

private def invalidFunding (hash : ByteString) : IO Unit := do
  let ctx := TxModels.TxM022.context hash .shared suggestion
  let some own := ownInput? ctx | throw (IO.userError "missing spending input")
  for (ref, amount) in [(own.txInInfoOutRef, 2000000), (fundingRef, 0), (fundingRef, -1)] do
    let changed := addJunkFrom ctx ref amount
    unless !validInputs changed && !validScriptContext changed do
      throw (IO.userError "duplicate reference or non-positive funding accepted")
  let token := TxModels.TxM022.context hash .shared
    { suggestion with asset := some ⟨lastPolicy, bytes 1 7, 1⟩ }
  let duplicate := addJunkFrom token fundingRef 2000000
  unless validScriptContext token && validInputs duplicate &&
      !CardanoLedgerApi.V2.validOutputs duplicate.scriptContextTxInfo.txInfoOutputs &&
      !validScriptContext duplicate do
    throw (IO.userError "duplicate output policy did not invalidate the mutation")

private def replay (fixture name expectedHash : String) (acceptsJunk keyBaseline : Bool)
    (one keyFirst two : Nat × Nat × Nat) : IO Unit := do
  let (hash, program) ← control fixture name expectedHash
  invalidFunding hash
  let check := checkCase (program := program) (hash := hash)
  let cont := TxModels.SpendingShape.Destination.continuation suggestion.datum
  check s!"{name} single" suggestion 0 1 true acceptsJunk one
  check s!"{name} key-first" { suggestion with outputs := .two (.key (bytes 28 3)) 2000000 0 cont }
    1 1 keyBaseline acceptsJunk keyFirst
  check s!"{name} double" { suggestion with outputs := .two cont 2000000 0 cont }
    0 2 true acceptsJunk two

/-- For enforcing, a key before the script blocks the baseline guard. For
    output_dependent all three shapes witness applicability and accept the edit. -/
def run : IO Unit := do
  replay "UP008" "enforcing" "e21ca2707f829187d132ebade676ffabe0bcb43cb191625ee4143e5f" false false
    (735, 540, 897) (540, 540, 540) (735, 540, 897)
  replay "UP010" "output_dependent" "c988dd668151710cdb060a1509185ab5301a7ec151a7373dcbc00b2d" true true
    (309, 338, 309) (412, 441, 412) (309, 441, 309)

end Formal.Universal.Properties.UP008.Tests.SharedExamples
