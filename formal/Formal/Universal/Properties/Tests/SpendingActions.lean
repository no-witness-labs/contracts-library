import Formal.Universal.Support.Execution
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Preparation.Program

namespace Formal.Universal.Properties.Tests.SpendingActions

open CardanoLedgerApi.V3 (ScriptContext findOwnInput validScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (State applyParams cekExecuteProgram initialState)
open Formal.Universal.Support (ledgerFuel runFor)

structure Action where
  name : String
  tag : Nat
  arity : Nat
  firstUnit : Nat

/-- Validate the action constructor and the binding to the supplied spending script. -/
def verifyBinding (label : String) (hash : ByteString) (action : Action)
    (ctx : ScriptContext) : IO Unit := do
  let some own := findOwnInput ctx | throw (IO.userError s!"{label}: missing spending input")
  let .SpendingScript ref (some datum) := ctx.scriptContextScriptInfo
    | throw (IO.userError s!"{label}: missing spending purpose or datum")
  let .Constr tag fields := ctx.scriptContextRedeemer
    | throw (IO.userError s!"{label}: expected a constructor redeemer")
  unless tag == action.tag && fields.length == action.arity &&
      own.txInInfoOutRef == ref && own.txInInfoResolved.txOutDatum == .OutputDatum datum &&
      own.txInInfoResolved.txOutAddress.addressCredential == .ScriptCredential hash &&
      ctx.scriptContextTxInfo.txInfoRedeemers == [(.Spending ref, ctx.scriptContextRedeemer)] do
    throw (IO.userError s!"{label}: wrong action or spending-input binding")
  unless validScriptContext ctx do throw (IO.userError s!"{label}: invalid context")

/-- Replay the accepted control at its first unit halt, its predecessor, and the registered bound. -/
def verifyUnit (label : String) (program : Program) (action : Action) (ctx : ScriptContext) : IO Unit := do
  let args := [toTerm ctx]
  let .Halt (.VCon .Unit) := cekExecuteProgram program args ledgerFuel
    | throw (IO.userError s!"{label}: no accepted witness at {ledgerFuel} steps")
  let .Program _ body := program
  let start := initialState (applyParams body args)
  let some (.Halt (.VCon .Unit)) := runFor start action.firstUnit
    | throw (IO.userError s!"{label}: unit halt missing at {action.firstUnit}")
  unless (runFor start (action.firstUnit - 1)).isNone do
    throw (IO.userError s!"{label}: already terminal at {action.firstUnit - 1}")

/-- Visit one supplied input for each named action of the four frozen spending programs. -/
def forEach {α : Type} (inputs : List α)
    (verify : String → ByteString → Program → Action → α → IO Unit) : IO Unit := do
  let panel : List (String × String × List Action) := [
    ("vault", "7ee33b926834bd7d983ca9d433cee0cc1918ed5bcb5f78ab795d7057", [⟨"Spend", 0, 0, 359⟩]),
    ("linear-vesting", "114e35c85d59745cb61ba73e1a9192467a4dae666a286a45f97a15f8",
      [⟨"Claim", 0, 0, 2745⟩, ⟨"Cancel", 1, 0, 1003⟩]),
    ("distribution-receipt", "49b1db9baa9f895aea2a9a8b1a7bf4cfc2babef3b4a2e99ca62b35c8",
      [⟨"Indexed", 0, 0, 1199⟩, ⟨"Unordered", 1, 0, 1237⟩]),
    ("quorum-certificate", "21b20a4aeeea7adf5ebf045476c3067a7490681837f34061dabc6c27",
      [⟨"Update", 0, 0, 1318⟩, ⟨"Ratify", 1, 0, 1395⟩, ⟨"Rotate", 2, 2, 2969⟩])]
  let mut remaining := inputs
  for (project, hashHex, actions) in panel do
    let moduleName := project.replace "-" "_"
    let selector := s!"{moduleName}.{moduleName}"
    let input ← Workflow.Input.read s!"Formal/Universal/Workflow/Tests/Projects/{project}/plutus.json" selector
    let target := (← IO.ofExcept (input.mapError toString)).target
    let digest ← IO.ofExcept (Workflow.Preparation.Program.scriptHashHex target.compiledCode)
    let [handler] := target.handlers.toList.filter (·.purpose == some .spend)
      | throw (IO.userError s!"{selector}: expected one spending handler")
    unless target.name == selector && target.plutusVersion == "v3" && (target.parameters.getD #[]).isEmpty &&
        digest == hashHex && handler.declaredHash == some digest do
      throw (IO.userError s!"{selector}: unexpected frozen program, hash or parameters")
    let some bytes := PlutusCore.UPLC.ScriptEncoding.Internal.hexStringToString digest.data []
      | throw (IO.userError s!"{selector}: invalid script hash")
    let hash : ByteString := ⟨String.mk bytes⟩
    let program ← IO.ofExcept (PlutusCore.UPLC.ScriptEncoding.Internal.singleCborEncodedScriptFromHex? target.compiledCode)
    for action in actions do
      let item :: rest := remaining | throw (IO.userError s!"{selector}: missing {action.name} witness")
      verify selector hash program action item
      remaining := rest
  unless remaining.isEmpty do throw (IO.userError "unexpected extra action inputs")

end Formal.Universal.Properties.Tests.SpendingActions
