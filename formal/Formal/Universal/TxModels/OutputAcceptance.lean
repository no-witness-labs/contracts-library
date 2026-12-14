import Formal.Universal.TxModels.OrderProfiles
import Formal.Universal.Workflow.Preparation.Program
import Formal.Universal.Support.Execution

/-! Bounded acceptance for actions with fixed inputs and unrestricted output lists. -/

namespace Formal.Universal.TxModels.OutputAcceptance

open CardanoLedgerApi.IsData.Class (toTerm)
open CardanoLedgerApi.V3 (ScriptContext TxOut)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (State runSteps initialState applyParams cekExecuteProgram)
open PlutusCore.UPLC.ScriptEncoding.Internal
open PlutusCore.ByteString (ByteString)
open OrderActions (Action spend)
open Support (runFor ledgerFuel)

def frozenTarget (code : String) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let .ok program := singleCborEncodedScriptFromHex? code | throwError "invalid frozen program"
  let .ok hex := Workflow.Preparation.Program.scriptHashHex code | throwError "invalid script hash"
  let some raw := hexStringToString hex.data [] | throwError "invalid hash encoding"
  pure (Lean.toExpr (program, (⟨String.mk raw⟩ : ByteString)))

inductive Case where
  | vault | referenceCancel | exampleCancel | update | ratify

def Case.action : Case → Action
  | .vault => .vault
  | .referenceCancel | .exampleCancel => .cancel
  | .update => .update
  | .ratify => .ratify

local elab "ownerSpend%" : term => frozenTarget TxModels.TxM015.compiledCode
local elab "referenceCancel%" : term => frozenTarget TxModels.Artifacts.LinearVesting.referenceCompiledCode
local elab "exampleCancel%" : term => frozenTarget TxModels.Artifacts.LinearVesting.aiken1121CompiledCode
local elab "committeeSpend%" : term => frozenTarget TxModels.TxM014.compiledCode

def Case.target : Case → Program × ByteString
  | .vault => ownerSpend%
  | .referenceCancel => referenceCancel%
  | .exampleCancel => exampleCancel%
  | .update | .ratify => committeeSpend%

private def start (c : Case) (ctx : ScriptContext) :=
  let .Program _ body := c.target.1
  initialState (applyParams body [toTerm ctx])

def accepts (c : Case) (ctx : ScriptContext) :=
  cekExecuteProgram c.target.1 [toTerm ctx] ledgerFuel = .Halt (.VCon .Unit)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
/-- The bound covers every output list, including arbitrarily long lists. -/
theorem terminal (c : Case) (hash : ByteString) (outs : List TxOut) :
    runFor (start c (spend hash c.action outs)) 2000 = some (.Halt (.VCon .Unit)) := by
  cases c <;> rfl

private theorem extendUnit {s : State} (n extra : Nat)
    (h : runFor s n = some (.Halt (.VCon .Unit))) :
    runSteps default s (n + extra) = .Halt (.VCon .Unit) := by
  induction n generalizing s with
  | zero => cases s <;> simp_all [runFor] <;> cases extra <;> simp_all [runSteps]
  | succ n ih => cases s <;> simp_all [Nat.succ_add, runFor, runSteps]

theorem accepted (c : Case) (hash : ByteString) (outs : List TxOut) :
    accepts c (spend hash c.action outs) := by
  have unit := extendUnit 2000 998000 (terminal c hash outs)
  unfold accepts
  unfold start at unit
  cases eq : c.target.1 with
  | Program _ _ => simpa only [eq] using unit

end Formal.Universal.TxModels.OutputAcceptance
