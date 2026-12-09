import Formal.Universal.TxModels.Common
import Formal.Universal.Properties.UP012.SignerPosition
import Formal.Universal.Properties.UP014.Definition
import Formal.Universal.Properties.UP015.Definition
import Formal.Universal.Workflow.Tests.TxModels.ActionSelection
import Formal.Universal.Workflow.Tests.TxModels.CompiledFixture

namespace Formal.Universal.Workflow.Tests.TxModels.PropertyChallenges

open Formal.Universal.TxModels (DataShape)
open Formal.Universal.Support.Continuations (firstContinuation? redirectContinuations)
open CardanoLedgerApi.V3
open PlutusCore.Data (Data)
open PlutusCore.ByteString (ByteString)
open Formal.Universal.Workflow Formal.Universal.Properties Formal.Universal.TxModels.TxBuilder

open CompiledFixture (bytes)

private def expectRefusal {α : Type} (result : Except String α) (reason : String) : IO Unit := do
  match result with
  | .error actual => unless actual == reason do throw (IO.userError s!"expected '{reason}', got '{actual}'")
  | .ok _ => throw (IO.userError s!"expected refusal: {reason}")

private def load (selector pinnedHash : String) (names : List String) : IO CompiledFixture.Fixture := do
  let fixture ← CompiledFixture.load
    "Formal/Universal/Workflow/Tests/Projects/property-compatibility/blueprint.json" selector pinnedHash
  let actions ← IO.ofExcept (ActionSelection.declaredActions fixture.target.definitions fixture.redeemerSchema)
  unless actions.size == names.length && names.all (fun name => actions.any (·.name == name)) do
    throw (IO.userError s!"{selector}: unexpected declared actions")
  if let first :: _ := names then
    match ActionSelection.select fixture.target first (.constr 0 [.bytes]) with
    | .error "constructor field count mismatch" => pure ()
    | _ => throw (IO.userError s!"{selector}: one-key datum control failed")
  return fixture

private def action (t : CompiledFixture.Fixture) (name : String) (datum : DataShape)
    (tag : Nat) (fields : List DataShape := []) : IO Nat := do
  let selected ← IO.ofExcept (ActionSelection.select t.target name datum fields)
  unless selected == tag do throw (IO.userError s!"{name}: unexpected constructor index")
  return selected

private def context (t : CompiledFixture.Fixture) (red datum : Data)
    (outputs : List TxOut) (signers : List PubKeyHash) : ScriptContext :=
  let own := input (bytes 32 10) 0 (toScript t.hash (ada 5200000) datum)
  Spend.context {
    own, outputs, signatories := signers, validFrom := 0
    fee := 200000, txId := bytes 32 11, redeemer := red }

/-- Every execution has the selected script, input, inline datum and spending-map entry. -/
private def observe (label : String) (t : CompiledFixture.Fixture) (red datum : Data)
    (ctx : ScriptContext) (expectUnit : Bool) : IO Unit := do
  let ref : TxOutRef := ⟨bytes 32 10, 0⟩
  let some own := findOwnInput ctx | throw (IO.userError s!"{label}: missing own input")
  unless validScriptContext ctx && own.txInInfoOutRef == ref &&
      own.txInInfoResolved.txOutAddress == scriptAddress t.hash &&
      own.txInInfoResolved.txOutDatum == .OutputDatum datum &&
      ctx.scriptContextScriptInfo == .SpendingScript ref (some datum) &&
      ctx.scriptContextRedeemer == red && ctx.scriptContextTxInfo.txInfoRedeemers == [(.Spending ref, red)] do
    throw (IO.userError s!"{label}: invalid or incoherent model witness")
  CompiledFixture.checkExecution label t.program ctx expectUnit
  IO.println s!"{label}: {if expectUnit then "unit" else "error"}"

private def checkDistribution : IO Unit := do
  let t ← load "distribution_receipt"
    "49b1db9baa9f895aea2a9a8b1a7bf4cfc2babef3b4a2e99ca62b35c8" ["Indexed", "Unordered"]
  let shape := DataShape.constr 0 [.bytes, .bytes]
  let indexed ← action t "Indexed" shape 0
  let unordered ← action t "Unordered" shape 1
  let primary := bytes 28 1
  let secondary := bytes 28 2
  let datum := Data.Constr 0 [.B primary, .B secondary]
  let outputs := [toKey primary (ada 3000000), toKey secondary (ada 2000000)]
  for (name, tag, survives) in [("Indexed", indexed, false), ("Unordered", unordered, true)] do
    let red := Data.Constr tag []
    let check := observe (t := t) (red := red) (datum := datum)
    let baseline := context t red datum outputs []
    let changed := UP015.reverseOutputs baseline
    unless changed.scriptContextTxInfo.txInfoOutputs != baseline.scriptContextTxInfo.txInfoOutputs do
      throw (IO.userError "output reversal was the identity")
    check s!"{name} baseline" baseline true
    check s!"{name} reversed" changed survives
    -- Keep both recipients and total value fixed while swapping their amounts.
    let amountsSwapped := [toKey primary (ada 2000000), toKey secondary (ada 3000000)]
    check s!"{name} incorrect amounts" (context t red datum amountsSwapped []) false
    let otherRecipient := [toKey primary (ada 3000000), toKey (bytes 28 3) (ada 2000000)]
    check s!"{name} incorrect recipient" (context t red datum otherRecipient []) false

private def checkQuorum : IO Unit := do
  let t ← load "quorum_certificate"
    "452b1339b5a0a536e15166ff38e1f8c441d5f1d9f2326c15d2774081" ["Update", "Ratify", "Rotate"]
  let shape := DataShape.constr 0 [.bytes, .bytes, .bytes]
  let update := Data.Constr (← action t "Update" shape 0) []
  let ratify := Data.Constr (← action t "Ratify" shape 1) []
  let rotateTag ← action t "Rotate" shape 2 [.bytes, .bytes]
  expectRefusal (ActionSelection.select t.target "Absent" shape) "undeclared action 'Absent'"
  let missing := t.target.handlers.map fun h => { h with datum := none }
  let param : ArgumentDescription := ⟨Lean.Json.mkObj [], none, none⟩
  expectRefusal (ActionSelection.select { t.target with handlers := missing } "Update" shape)
    "spending datum schema is missing"
  expectRefusal (ActionSelection.select { t.target with parameters := some #[param] } "Update" shape)
    "parameterized targets are unsupported"
  let branch := Lean.Json.mkObj [("title", "A"), ("dataType", "constructor"), ("index", 0), ("fields", Lean.Json.arr #[])]
  let dup := Lean.Json.mkObj [("anyOf", Lean.Json.arr #[branch, branch.setObjVal! "title" "B"])]
  let ref := Lean.Json.mkObj [("$ref", "#/definitions/X"), ("anyOf", Lean.Json.arr #[branch])]
  expectRefusal (ActionSelection.declaredActions none dup) "empty action name or ambiguous action declaration"
  expectRefusal (ActionSelection.declaredActions none (dup.setObjVal! "allOf" (Lean.Json.arr #[]))) "unsupported schema keyword 'allOf'"
  expectRefusal (ActionSelection.declaredActions none ref) "unsupported schema keyword 'anyOf'"
  expectRefusal (ActionSelection.select t.target "Rotate" shape []) "constructor field count mismatch"
  expectRefusal (ActionSelection.select t.target "Rotate" shape [.bytes, .constr 0 []]) "model constructor does not match schema"
  let outsider := bytes 28 1
  let a := bytes 28 2
  let b := bytes 28 3
  let c := bytes 28 4
  let datum := Data.Constr 0 [.B a, .B b, .B c]
  let spend (red : Data) := context t red datum [toKey a (ada 5000000)]
  let pair (label : String) (red : Data) (signers : List PubKeyHash) (survives : Bool) := do
    let baseline := spend red signers
    let changed := UP012.dropSignerAt 0 baseline
    unless !signers.isEmpty && changed.scriptContextTxInfo.txInfoSignatories == signers.tail do
      throw (IO.userError s!"{label}: expected removal at position zero")
    observe s!"{label} baseline" t red datum baseline true
    observe s!"{label} removed first signer" t red datum changed survives
  for (label, signers) in [("AB", [a,b]), ("AC", [a,c]), ("BC", [b,c])] do
    pair s!"Update {label}" update signers false
  pair "Update ABC" update [a,b,c] true
  pair "Update outsider+AB" update [outsider,a,b] true
  pair "Ratify ABC" ratify [a,b,c] false
  pair "Ratify outsider+ABC" ratify [outsider,a,b,c] true
  observe "Update outsider+A" t update datum (spend update [outsider,a]) false
  observe "Ratify outsider+AB" t ratify datum (spend ratify [outsider,a,b]) false

  let incoming := bytes 28 5
  let replacement := fun (old new : ByteString) => Data.Constr rotateTag [.B old, .B new]
  let committee := fun (x y z : ByteString) => Data.Constr 0 [.B x, .B y, .B z]
  let successor := fun (next : Data) => toScript t.hash (ada 5000000) next
  let unanimous := [a, b, c]
  let rotate := replacement b incoming
  let next := committee a incoming c
  let baseline := context t rotate datum [successor next] unanimous
  let check := observe (t := t) (red := rotate) (datum := datum)
  check "Rotate B baseline" baseline true
  for (slot, outgoing, expected) in [("A", a, committee incoming b c), ("C", c, committee a b incoming)] do
    let red := replacement outgoing incoming
    observe s!"Rotate {slot} baseline" t red datum (context t red datum [successor expected] unanimous) true

  -- UP-012 removes the first signer from the accepted rotation.
  check "Rotate removed first signer" (UP012.dropSignerAt 0 baseline) false
  check "Rotate signed by successor committee" (context t rotate datum [successor next] [a, c, incoming]) false

  -- UP-014 also requires rejection of the redirected original and a genuinely different valid replacement.
  let redirected := redirectContinuations baseline
  check "Rotate redirected continuation" redirected false
  let secondChange := committee a incoming (bytes 28 6)
  let changed := UP014.replaceDatum baseline secondChange
  unless (firstContinuation? baseline).map (·.txOutDatum) == some (.OutputDatum next) &&
      secondChange != next && (firstContinuation? changed).map (·.txOutDatum) == some (.OutputDatum secondChange) do
    throw (IO.userError "unexpected Rotate datum replacement")
  check "Rotate changed another member" changed false
  check "Rotate missing continuation" (spend rotate unanimous) false
  let noDatum := { successor next with txOutDatum := .NoOutputDatum }
  check "Rotate missing inline datum" (context t rotate datum [noDatum] unanimous) false
  let staked := { successor next with txOutAddress :=
    ⟨.ScriptCredential t.hash, some (.StakingHash (.PubKeyCredential a))⟩ }
  check "Rotate different staking credential" (context t rotate datum [staked] unanimous) false
  let duplicate := toScript t.hash (ada 2500000) next
  check "Rotate duplicate continuation" (context t rotate datum [duplicate, duplicate] unanimous) false
  for (label, outgoing, proposed) in [("absent outgoing", outsider, incoming), ("existing incoming", b, a)] do
    let red := replacement outgoing proposed
    let claimed := if outgoing == outsider then datum else committee a proposed c
    observe s!"Rotate {label}" t red datum (context t red datum [successor claimed] unanimous) false

#eval checkDistribution
#eval checkQuorum

end Formal.Universal.Workflow.Tests.TxModels.PropertyChallenges
