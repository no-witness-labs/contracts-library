import Formal.Universal.Properties.UP015.OrderPolicy
import Formal.Universal.Properties.Tests.ContinuationFamilies
import Formal.Universal.TxModels.Definitions.TxM014
import Formal.Universal.TxModels.Definitions.TxM015
import Formal.Universal.TxModels.Artifacts.LinearVesting
import Formal.Universal.TxModels.OrderActions
import Formal.Universal.Workflow.Preparation.Program

/-! Test-only first-output rules falsified by the frozen compiled validators.
Each counterexample uses an accepted, rule-compliant original and an accepted
reversal which the imposed rule forbids. -/

namespace Formal.Universal.Properties.UP015.Tests.OrderCounterexamples

open CardanoLedgerApi.V3 (ScriptContext TxOut validScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (State cekExecuteProgram)
open PlutusCore.UPLC.ScriptEncoding.Internal
open PlutusCore.ByteString (ByteString)
open Formal.Universal.Support (ledgerFuel rejectedWithin)
open Formal.Universal.TxModels

def frozenTarget (code : String) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let .ok program := singleCborEncodedScriptFromHex? code | throwError "invalid frozen program"
  let .ok hex := Workflow.Preparation.Program.scriptHashHex code | throwError "invalid script hash"
  let some raw := hexStringToString hex.data [] | throwError "invalid hash encoding"
  pure (Lean.toExpr (program, (⟨String.mk raw⟩ : ByteString)))

private def key (n : Nat) : ByteString := ⟨String.mk (List.replicate 28 (Char.ofNat n))⟩

private def accepts (program : Program) (ctx : ScriptContext) : Prop :=
  cekExecuteProgram program [toTerm ctx] ledgerFuel = .Halt (.VCon .Unit)

private def rejects (program : Program) (ctx : ScriptContext) : Prop :=
  rejectedWithin program [toTerm ctx] ledgerFuel

private def isUnit : State → Bool
  | .Halt (.VCon .Unit) => true
  | _ => false

private theorem unitAccepted (program : Program) (ctx : ScriptContext)
    (h : isUnit (cekExecuteProgram program [toTerm ctx] ledgerFuel) = true) : accepts program ctx := by
  unfold accepts
  unfold isUnit at h
  split at h <;> first | assumption | contradiction

/-- The wrong rule has a genuine forbidden reversal and falsifies both its branch
    and the full v2 statement on the original model domain. -/
def Refuted {A : Type} (program : Program) (context : A → ScriptContext)
    (rule : List TxOut → Bool) : Prop :=
  let allowed := fun (_ : A) => rule
  OrderPolicy.applicability reversal allowed false validScriptContext (accepts program) context ∧
  ¬ OrderPolicy.reorderBranch reversal allowed false validScriptContext (accepts program) (rejects program) context ∧
  ¬ OrderPolicy.statement reversal allowed validScriptContext (accepts program) (rejects program) context

private theorem refuteAt {A : Type} (program : Program) (context : A → ScriptContext)
    (rule : List TxOut → Bool) (p : A)
    (valid : validScriptContext (context p) = true)
    (accepted : accepts program (context p))
    (allowed : rule (context p).scriptContextTxInfo.txInfoOutputs = true)
    (revValid : validScriptContext (reversal.apply (context p)) = true)
    (changed : (reversal.apply (context p)).scriptContextTxInfo.txInfoOutputs ≠
      (context p).scriptContextTxInfo.txInfoOutputs)
    (forbidden : rule (reversal.apply (context p)).scriptContextTxInfo.txInfoOutputs = false)
    (revAccepted : accepts program (reversal.apply (context p))) : Refuted program context rule := by
  refine ⟨⟨p, valid, accepted, allowed, revValid, changed, forbidden⟩, ?_⟩
  have noRejection := Formal.Universal.Properties.Tests.ContinuationFamilies.acceptance_excludes_rejection
    program _ ledgerFuel revAccepted
  have failsBranch : ¬ OrderPolicy.reorderBranch reversal (fun _ => rule) false validScriptContext
      (accepts program) (rejects program) context :=
    fun h => noRejection (h p valid accepted allowed revValid forbidden)
  exact ⟨failsBranch, fun h => failsBranch ((OrderPolicy.splitEquivalent ..).mp h).2.2⟩

namespace Vault

/-- Two recipients receive 2 ADA and 3 ADA. The input's owner signs. -/
def outputs : List TxOut := TxM015.orderWitness

def spend (hash : ByteString) (_ : Unit) : ScriptContext := TxM015.spend hash outputs

/-- The deliberately imposed rule requires the 2 ADA recipient first. -/
def firstRecipient (os : List TxOut) : Bool :=
  os.head?.any fun o => o.txOutAddress.addressCredential == .PubKeyCredential (key 7)

def outputOrderAllowed (_ : Unit) := firstRecipient

local elab "vaultTarget%" : term => frozenTarget TxM015.compiledCode
private def target : Program × ByteString := vaultTarget%

theorem wrongOrder : Refuted target.1 (TxM015.spend target.2) firstRecipient := by
  apply refuteAt _ _ _ outputs <;> first | exact unitAccepted _ _ (by native_decide) | native_decide

end Vault

namespace Rotate

/-- The correct A,D,C successor receives 2.5 ADA, as does the unrelated payout. -/
def leaves : TxM014.Leaves := ⟨key 3, key 6, key 5, key 8, 2500000, false⟩

def rotate (hash : ByteString) (_ : Unit) : ScriptContext := TxM014.rotate hash leaves

/-- The deliberately imposed rule requires the script successor first. -/
def successorFirst (os : List TxOut) : Bool :=
  os.head?.any fun o => match o.txOutAddress.addressCredential with
    | .ScriptCredential _ => true
    | _ => false

def outputOrderAllowed (_ : Unit) := successorFirst

local elab "quorumTarget%" : term => frozenTarget TxM014.compiledCode
private def target : Program × ByteString := quorumTarget%

theorem wrongOrder : Refuted target.1 (TxM014.rotate target.2) successorFirst := by
  apply refuteAt _ _ _ leaves <;> first | exact unitAccepted _ _ (by native_decide) | native_decide

end Rotate

namespace Payments

/-- The imposed policy requires the witness's first recipient to remain first.
    Cancel pays the locker; Update and Ratify pay the same two keys as Spend. -/
private def wrongOrder (target : Program × ByteString) (action : OrderActions.Action)
    (recipient : ByteString) : Prop :=
  Refuted target.1 (OrderActions.spend target.2 action)
    (fun os => os.head?.any fun o => o.txOutAddress.addressCredential == .PubKeyCredential recipient)

local elab "referenceVesting%" : term => frozenTarget Artifacts.LinearVesting.referenceCompiledCode
local elab "exampleVesting%" : term => frozenTarget Artifacts.LinearVesting.aiken1121CompiledCode

theorem cancel :
    wrongOrder referenceVesting% .cancel (key 4) ∧ wrongOrder exampleVesting% .cancel (key 4) := by
  constructor <;> unfold wrongOrder <;>
    apply refuteAt _ _ _ (OrderActions.orderWitness .cancel) <;>
    first | exact unitAccepted _ _ (by native_decide) | native_decide

theorem update : wrongOrder Rotate.target .update (key 7) := by
  unfold wrongOrder
  apply refuteAt _ _ _ (OrderActions.orderWitness .update) <;>
    first | exact unitAccepted _ _ (by native_decide) | native_decide

theorem ratify : wrongOrder Rotate.target .ratify (key 7) := by
  unfold wrongOrder
  apply refuteAt _ _ _ (OrderActions.orderWitness .ratify) <;>
    first | exact unitAccepted _ _ (by native_decide) | native_decide

end Payments

#print axioms Payments.cancel
#print axioms Payments.update
#print axioms Payments.ratify
#print axioms Vault.wrongOrder
#print axioms Rotate.wrongOrder

end Formal.Universal.Properties.UP015.Tests.OrderCounterexamples
