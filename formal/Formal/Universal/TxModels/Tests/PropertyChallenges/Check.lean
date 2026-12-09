import Formal.Universal.Properties.UP012.SignerPosition
import Formal.Universal.Properties.UP015.Definition
import Formal.Universal.TxModels.Tests.FieldlessActions.Select
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Preparation.Program

namespace Formal.Universal.TxModels.Tests.PropertyChallenges

open CardanoLedgerApi.V3
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.Data (Data)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (initialState applyParams)
open PlutusCore.UPLC.ScriptEncoding.Internal (singleCborEncodedScriptFromHex? hexStringToString)
open Formal.Universal.Workflow Formal.Universal.Properties Formal.Universal.TxModels.TxBuilder

private def bytes (length byte : Nat) : ByteString := ⟨String.mk (List.replicate length (Char.ofNat byte))⟩

private structure Target where
  hash : ByteString
  program : Program
  firstTag : Nat
  secondTag : Nat

private def load (selector pinnedHash action0 action1 : String) (datumShape : DataShape) : IO Target := do
  let path := "Formal/Universal/TxModels/Tests/PropertyChallenges/blueprint.json"
  let t := (← IO.ofExcept ((← Input.read path selector).mapError toString)).target
  let hex ← IO.ofExcept (Preparation.Program.scriptHashHex t.compiledCode)
  let some key := hexStringToString hex.data [] | throw (IO.userError "invalid hash bytes")
  let some spend := t.handlers.find? (·.purpose == some .spend) | throw (IO.userError "missing spend")
  unless hex == pinnedHash && spend.declaredHash == some hex do throw (IO.userError s!"{selector}: hash mismatch")
  match FieldlessActions.select t action0 with
  | .error "constructor field count mismatch" => pure ()
  | _ => throw (IO.userError s!"{selector}: expected the one-key model to refuse the datum")
  let some red := spend.redeemer | throw (IO.userError "missing redeemer schema")
  let actions ← IO.ofExcept (FieldlessActions.declaredActions t.definitions red.schema)
  unless actions.size == 2 do throw (IO.userError s!"{selector}: unexpected action inventory")
  let tag0 ← IO.ofExcept (FieldlessActions.select t action0 datumShape)
  let tag1 ← IO.ofExcept (FieldlessActions.select t action1 datumShape)
  unless tag0 == 0 && tag1 == 1 do throw (IO.userError s!"{selector}: unexpected action tags")
  return ⟨⟨String.mk key⟩, ← IO.ofExcept (singleCborEncodedScriptFromHex? t.compiledCode), tag0, tag1⟩

private def context (t : Target) (tag : Nat) (datum : Data)
    (outputs : List TxOut) (signers : List PubKeyHash) : ScriptContext :=
  let own := input (bytes 32 10) 0 (toScript t.hash (ada 5200000) datum)
  Spend.context {
    own, outputs, signatories := signers, validFrom := 0
    fee := 200000, txId := bytes 32 11, redeemer := .Constr tag [] }

/-- Every execution has the selected script, input, inline datum and spending-map entry. -/
private def observe (label : String) (t : Target) (tag : Nat) (datum : Data)
    (ctx : ScriptContext) (expectUnit : Bool) : IO Unit := do
  let ref : TxOutRef := ⟨bytes 32 10, 0⟩
  let some own := findOwnInput ctx | throw (IO.userError s!"{label}: missing own input")
  let red := Data.Constr tag []
  unless validScriptContext ctx && own.txInInfoOutRef == ref &&
      own.txInInfoResolved.txOutAddress == scriptAddress t.hash &&
      own.txInInfoResolved.txOutDatum == .OutputDatum datum &&
      ctx.scriptContextScriptInfo == .SpendingScript ref (some datum) &&
      ctx.scriptContextRedeemer == red && ctx.scriptContextTxInfo.txInfoRedeemers == [(.Spending ref, red)] do
    throw (IO.userError s!"{label}: invalid or incoherent model witness")
  let .Program _ body := t.program
  let outcome ← match Formal.Universal.Support.runFor (initialState (applyParams body [toTerm ctx])) 1000000 with
    | some (.Halt (.VCon .Unit)) => pure true
    | some .Error => pure false
    | none => throw (IO.userError s!"{label}: CEK step limit reached")
    | _ => throw (IO.userError s!"{label}: unexpected CEK state or return value")
  unless outcome == expectUnit do throw (IO.userError s!"{label}: unexpected compiled outcome")
  IO.println s!"{label}: {if outcome then "unit" else "error"}"

private def checkDistribution : IO Unit := do
  let t ← load "distribution_receipt" "49b1db9baa9f895aea2a9a8b1a7bf4cfc2babef3b4a2e99ca62b35c8" "Indexed" "Unordered" (.constr 0 [.bytes, .bytes])
  let primary := bytes 28 1
  let secondary := bytes 28 2
  let datum := Data.Constr 0 [.B primary, .B secondary]
  let outputs := [toKey primary (ada 3000000), toKey secondary (ada 2000000)]
  for (name, tag, survives) in [("Indexed", t.firstTag, false), ("Unordered", t.secondTag, true)] do
    let check := observe (t := t) (tag := tag) (datum := datum)
    let baseline := context t tag datum outputs []
    let changed := UP015.reverseOutputs baseline
    unless changed.scriptContextTxInfo.txInfoOutputs != baseline.scriptContextTxInfo.txInfoOutputs do
      throw (IO.userError "output reversal was the identity")
    check s!"{name} baseline" baseline true
    check s!"{name} reversed" changed survives
    -- Keep both recipients and total value fixed while swapping their amounts.
    let amountsSwapped := [toKey primary (ada 2000000), toKey secondary (ada 3000000)]
    check s!"{name} incorrect amounts" (context t tag datum amountsSwapped []) false
    let otherRecipient := [toKey primary (ada 3000000), toKey (bytes 28 3) (ada 2000000)]
    check s!"{name} incorrect recipient" (context t tag datum otherRecipient []) false

private def checkQuorum : IO Unit := do
  let t ← load "quorum_certificate" "b9e2026d1387199c43fa1bf266df9a5c04ab06a00d57f6466ce44271" "Update" "Ratify" (.constr 0 [.bytes, .bytes, .bytes])
  let outsider := bytes 28 1
  let a := bytes 28 2
  let b := bytes 28 3
  let c := bytes 28 4
  let datum := Data.Constr 0 [.B a, .B b, .B c]
  let spend (tag : Nat) := context t tag datum [toKey a (ada 5000000)]
  let pair (label : String) (tag : Nat) (signers : List PubKeyHash) (survives : Bool) := do
    let baseline := spend tag signers
    let changed := UP012.dropSignerAt 0 baseline
    unless !signers.isEmpty && changed.scriptContextTxInfo.txInfoSignatories == signers.tail do
      throw (IO.userError s!"{label}: expected removal at position zero")
    observe s!"{label} baseline" t tag datum baseline true
    observe s!"{label} removed first signer" t tag datum changed survives
  for (label, signers) in [("AB", [a,b]), ("AC", [a,c]), ("BC", [b,c])] do
    pair s!"Update {label}" t.firstTag signers false
  pair "Update ABC" t.firstTag [a,b,c] true
  pair "Update outsider+AB" t.firstTag [outsider,a,b] true
  pair "Ratify ABC" t.secondTag [a,b,c] false
  pair "Ratify outsider+ABC" t.secondTag [outsider,a,b,c] true
  observe "Update outsider+A" t t.firstTag datum (spend t.firstTag [outsider,a]) false
  observe "Ratify outsider+AB" t t.secondTag datum (spend t.secondTag [outsider,a,b]) false

#eval checkDistribution
#eval checkQuorum

end Formal.Universal.TxModels.Tests.PropertyChallenges
