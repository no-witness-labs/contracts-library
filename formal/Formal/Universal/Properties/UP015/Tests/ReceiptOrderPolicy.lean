import Formal.Universal.Properties.UP015.OrderPolicy
import Formal.Universal.TxModels.ReceiptOrderPolicy
import Formal.Universal.Workflow.Preparation.Program
import Formal.Universal.Support.Execution
import Blaster

/-! One model-derived policy per Aiken action on the independently pinned receipt.
The implications quantify over all four payment keys, both orders and every signer list. -/

set_option autoImplicit false
set_option Elab.async false

namespace Formal.Universal.Properties.UP015.Tests.ReceiptOrderPolicy

open CardanoLedgerApi.V3 (ScriptContext validScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (State cekExecuteProgram initialState applyParams)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.ScriptEncoding.Internal

local elab "receiptProgram%" : term => do
  let .ok p := singleCborEncodedScriptFromHex? TxModels.Receipt.compiledCode
    | throwError "invalid frozen receipt bytecode"
  pure (Lean.toExpr p)

private def program : Program := receiptProgram%
private def hashHex := "49b1db9baa9f895aea2a9a8b1a7bf4cfc2babef3b4a2e99ca62b35c8"
example : (Workflow.Preparation.Program.scriptHashHex
    TxModels.Receipt.compiledCode).toOption = some hashHex := by native_decide

local elab "receiptHash%" : term => do
  let .ok hex := Workflow.Preparation.Program.scriptHashHex
      TxModels.Receipt.compiledCode | throwError "cannot compute script hash"
  let some raw := hexStringToString hex.data [] | throwError "invalid hash encoding"
  pure (Lean.toExpr (⟨String.mk raw⟩ : ByteString))

def targetHash : ByteString := receiptHash%

def accepts (ctx : ScriptContext) : Prop :=
  cekExecuteProgram program [toTerm ctx] 1000000 = .Halt (.VCon .Unit)

def rejects (ctx : ScriptContext) : Prop :=
  Formal.Universal.Support.rejectedWithin program [toTerm ctx] 1000000

def context (a : TxModels.Receipt.Action) :=
  TxModels.Receipt.context targetHash a

def swap (p : TxModels.Receipt.Leaves) := {p with secondaryFirst := !p.secondaryFirst}

theorem swapped (a : TxModels.Receipt.Action)
    (p : TxModels.Receipt.Leaves) :
    reversal.apply (context a p) = context a (swap p) := by
  rcases p with ⟨a,b,c,d,order,sigs⟩
  cases order <;> rfl

theorem indexedAccepted (p : TxModels.Receipt.Leaves) :
    accepts (context .indexed p) →
    TxModels.ReceiptOrderPolicy.indexed p (context .indexed p).scriptContextTxInfo.txInfoOutputs = true ∧
    TxModels.ReceiptOrderPolicy.indexed p (context .indexed (swap p)).scriptContextTxInfo.txInfoOutputs = false ∧
    rejects (context .indexed (swap p)) := by
  rcases p with ⟨namedFirst, namedSecond, paidFirst, paidSecond, order, signers⟩
  cases order <;> blaster

theorem indexedConforms :
    OrderPolicy.statement reversal TxModels.ReceiptOrderPolicy.indexed validScriptContext
      accepts rejects (context .indexed) := by
  intro p _ accepted
  obtain ⟨before, after, rejection⟩ := indexedAccepted p accepted
  refine ⟨before, ?_⟩
  intro _
  rw [swapped, after]
  exact rejection

theorem unorderedAccepted (p : TxModels.Receipt.Leaves) :
    accepts (context .unordered p) → accepts (context .unordered (swap p)) := by
  rcases p with ⟨namedFirst, namedSecond, paidFirst, paidSecond, order, signers⟩
  cases order <;> blaster

theorem unorderedConforms :
    OrderPolicy.statement reversal TxModels.ReceiptOrderPolicy.unordered validScriptContext
      accepts rejects (context .unordered) := by
  intro p _ ha
  refine ⟨rfl, fun _ => ?_⟩
  rw [swapped]
  exact unorderedAccepted p ha

private def key (n : Nat) : ByteString := ⟨String.mk (List.replicate 28 (Char.ofNat n))⟩
private def leaf : TxModels.Receipt.Leaves :=
  ⟨key 3, key 4, key 3, key 4, false, []⟩

private def isUnit : State → Bool
  | .Halt (.VCon .Unit) => true
  | _ => false

private theorem unitIff (s : State) : isUnit s = true ↔ s = .Halt (.VCon .Unit) := by
  constructor
  · unfold isUnit
    split <;> simp_all
  · rintro rfl
    rfl

theorem indexedForbiddenWitness :
    OrderPolicy.applicability reversal TxModels.ReceiptOrderPolicy.indexed false
      validScriptContext accepts (context .indexed) := by
  refine ⟨leaf, by native_decide, ?_, by native_decide, by native_decide, by native_decide, by native_decide⟩
  exact (unitIff _).1 (by native_decide)

theorem unorderedPermittedWitness :
    OrderPolicy.applicability reversal TxModels.ReceiptOrderPolicy.unordered true
      validScriptContext accepts (context .unordered) := by
  refine ⟨leaf, by native_decide, ?_, rfl, by native_decide, by native_decide, rfl⟩
  exact (unitIff _).1 (by native_decide)

/-- Requiring preservation for Indexed gives a concrete counterexample on the same program. -/
theorem wrongIndexedPolicy :
    ¬ OrderPolicy.statement reversal TxModels.ReceiptOrderPolicy.unordered validScriptContext
      accepts rejects (context .indexed) := by
  intro h
  have accepted : accepts (context .indexed leaf) := (unitIff _).1 (by native_decide)
  have reversedAccepts : accepts (reversal.apply (context .indexed leaf)) :=
    (h leaf (by native_decide) accepted).2 (by native_decide)
  have reachedUnit := (unitIff _).2 reversedAccepts
  revert reachedUnit
  native_decide

/-- Unordered admits a valid baseline whose first output violates the imposed Indexed rule. -/
theorem wrongUnorderedPolicy :
    ¬ OrderPolicy.statement reversal TxModels.ReceiptOrderPolicy.indexed validScriptContext
      accepts rejects (context .unordered) := by
  intro h
  let q := swap leaf
  have accepted : accepts (context .unordered q) := (unitIff _).1 (by native_decide)
  have original := (h q (by native_decide) accepted).1
  revert original
  native_decide

theorem indexedHasNoPermittedReversal :
    ¬ OrderPolicy.applicability reversal TxModels.ReceiptOrderPolicy.indexed true
      validScriptContext accepts (context .indexed) := by
  rintro ⟨p, _, accepted, _, _, _, allowed⟩
  rw [swapped, (indexedAccepted p accepted).2.1] at allowed
  exact Bool.false_ne_true allowed

theorem unorderedHasNoForbiddenReversal :
    ¬ OrderPolicy.applicability reversal TxModels.ReceiptOrderPolicy.unordered false
      validScriptContext accepts (context .unordered) := by
  rintro ⟨_, _, _, _, _, _, disallowed⟩
  exact Bool.false_ne_true disallowed.symm

private def start (ctx : ScriptContext) :=
  let .Program _ body := program
  initialState (applyParams body [toTerm ctx])

theorem terminalBy2000 (a : TxModels.Receipt.Action) (p : TxModels.Receipt.Leaves) :
    (Formal.Universal.Support.runFor (start (context a p)) 2000).isSome = true := by
  rcases p with ⟨namedFirst,namedSecond,paidFirst,paidSecond,order,signers⟩
  cases a <;> cases order <;> blaster

theorem reversalTerminalBy2000 (a : TxModels.Receipt.Action) (p : TxModels.Receipt.Leaves) :
    (Formal.Universal.Support.runFor (start (reversal.apply (context a p))) 2000).isSome = true := by
  rw [swapped]
  exact terminalBy2000 a (swap p)

#print axioms terminalBy2000
#print axioms reversalTerminalBy2000
#print axioms indexedConforms
#print axioms unorderedConforms
#print axioms indexedForbiddenWitness
#print axioms unorderedPermittedWitness
#print axioms indexedHasNoPermittedReversal
#print axioms unorderedHasNoForbiddenReversal
#print axioms wrongIndexedPolicy
#print axioms wrongUnorderedPolicy

end Formal.Universal.Properties.UP015.Tests.ReceiptOrderPolicy
