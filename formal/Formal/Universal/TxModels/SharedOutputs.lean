import Formal.Universal.TxModels.ContinuationGuards
import Formal.Universal.TxModels.Definitions.TxM016

/-! Acceptance preserved under arbitrary output changes excludes the redirect guard. -/
set_option autoImplicit false

namespace Formal.Universal.TxModels.SharedOutputs

open CardanoLedgerApi.IsData.Class (IsData toTerm)
open CardanoLedgerApi.V2.Contexts (txInfoOutputsToListData)
open CardanoLedgerApi.V3 (ScriptContext TxOut)
open PlutusCore.Data (Data)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open Support (acceptance_excludes_rejection)
open Support.Continuations (withOutputs redirectContinuations ownInput?)
open TxM016 (spend Leaves)
open ContinuationGuards (Unreachable)

/-- Keep the two constructor spines and replace only the third TxInfo field.
    The suffix starts with the fee. All non-output data are shared. -/
def envelope (inputs refs redeemer purpose : Data) (rest outs : List Data) : Data :=
  .Constr 0 [.Constr 0 (inputs :: refs :: .List outs :: rest), redeemer, purpose]

private def suffix (c : ScriptContext) : List Data :=
  match IsData.toData c.scriptContextTxInfo with
  | .Constr _ (_ :: _ :: _ :: rest) => rest
  | _ => []

/-- Definitional equality checks the envelope against the project's V3 encoder. -/
theorem encode (c : ScriptContext) (outs : List TxOut) :
    toTerm (withOutputs c outs) =
      .Const (.Data (envelope
        (IsData.toData c.scriptContextTxInfo.txInfoInputs)
        (IsData.toData c.scriptContextTxInfo.txInfoReferenceInputs)
        c.scriptContextRedeemer (IsData.toData c.scriptContextScriptInfo)
        (suffix c) (txInfoOutputsToListData outs))) := rfl

/-- Separate the input counts so a solver can reduce an input-length test
    without traversing a symbolic list. Each input is arbitrary raw data. -/
def Independent (program : Program) (fuel : Nat) : Prop :=
  (∀ (input refs redeemer purpose : Data) (rest before after : List Data),
    cekExecuteProgram program [.Const (.Data (envelope (.List [input]) refs redeemer purpose rest before))] fuel =
      .Halt (.VCon .Unit) →
    cekExecuteProgram program [.Const (.Data (envelope (.List [input]) refs redeemer purpose rest after))] fuel =
      .Halt (.VCon .Unit)) ∧
  (∀ (input other refs redeemer purpose : Data) (rest before after : List Data),
    cekExecuteProgram program [.Const (.Data (envelope (.List [input, other]) refs redeemer purpose rest before))] fuel =
      .Halt (.VCon .Unit) →
    cekExecuteProgram program [.Const (.Data (envelope (.List [input, other]) refs redeemer purpose rest after))] fuel =
      .Halt (.VCon .Unit))

def short (c : ScriptContext) : Prop :=
  (∃ input, IsData.toData c.scriptContextTxInfo.txInfoInputs = .List [input]) ∨
  (∃ input other, IsData.toData c.scriptContextTxInfo.txInfoInputs = .List [input, other])

/-- Every TxM-016 context has an own input and at most one additional input. -/
theorem covers (hash : ByteString) (p : Leaves) : short (spend hash p) := by
  rcases p with ⟨_, _, _, _, _, _, _, _, feeInput, _, _⟩
  cases feeInput with
  | none => exact .inl ⟨_, rfl⟩
  | some pair => cases pair; exact .inr ⟨_, _, rfl⟩

theorem preserves (program : Program) (fuel : Nat) (h : Independent program fuel)
    (c : ScriptContext) (shape : short c) (outs : List TxOut)
    (accepted : cekExecuteProgram program [toTerm c] fuel = .Halt (.VCon .Unit)) :
    cekExecuteProgram program [toTerm (withOutputs c outs)] fuel = .Halt (.VCon .Unit) := by
  change cekExecuteProgram program [toTerm (withOutputs c c.scriptContextTxInfo.txInfoOutputs)] fuel =
    .Halt (.VCon .Unit) at accepted
  rw [encode] at accepted ⊢
  rcases shape with ⟨i, hi⟩ | ⟨i, j, hij⟩
  · rw [hi] at accepted ⊢
    exact h.1 i _ _ _ _ _ _ accepted
  · rw [hij] at accepted ⊢
    exact h.2 i j _ _ _ _ _ _ accepted

theorem unreachable (program : Program) (fuel : Nat) (hash : ByteString)
    (h : Independent program fuel) : Unreachable program fuel (spend hash) := by
  intro p accepted
  apply acceptance_excludes_rejection
  unfold redirectContinuations
  cases ownInput? (spend hash p) with
  | none => exact accepted
  | some _ => exact preserves program fuel h _ (covers hash p) _ accepted

end Formal.Universal.TxModels.SharedOutputs
