import Formal.Universal.TxModels.Definitions.TxM016
import Formal.Universal.Support.Execution

set_option autoImplicit false

namespace Formal.Universal.Properties.FirstOutput

open CardanoLedgerApi.IsData.Class (IsData toTerm)
open CardanoLedgerApi.V3 (ScriptContext TxOut StakingCredential TxInInfo)
open PlutusCore.Data (Data)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (State initialState applyParams)
open Formal.Universal.Support (runFor rejectedWithin)
open Formal.Universal.TxModels

/-- Spend the first input, which has this script payment credential and no
    stake. The remaining fields include the first output’s value and datum. -/
def envelope (hash : ByteString) (ref redeemer dat : Data)
    (ownFields moreInputs tailData headFields moreOutputs : List Data)
    (payment stake : Data) : Data :=
  let own : Data := .Constr 0 [.Constr 1 [.B hash], .Constr 1 []]
  let resolved : Data := .Constr 0 (own :: ownFields)
  let inputs : Data := .List (.Constr 0 [ref, resolved] :: moreInputs)
  let out : Data := .Constr 0 (.Constr 0 [payment, stake] :: headFields)
  .Constr 0 [.Constr 0 (inputs :: .List [] :: .List (out :: moreOutputs) :: tailData),
             redeemer, .Constr 1 [ref, .Constr 0 [dat]]]

def errorAt (program : Program) (steps : Nat) (d : Data) : Prop :=
  let .Program _ body := program
  runFor (initialState (applyParams body [.Const (.Data d)])) steps = some .Error

private theorem errorPersists (s : State) (n extra : Nat)
    (h : runFor s n = some .Error) : runFor s (n + extra) = some .Error := by
  induction n generalizing s with
  | zero => cases s <;> simp_all only [Nat.zero_add, runFor] <;> contradiction
  | succ n ih => cases s <;> simp_all only [Nat.succ_add, runFor]

theorem rejectedAt {program : Program} {n fuel : Nat} {d : Data}
    (h : errorAt program n d) (enough : n ≤ fuel) :
    rejectedWithin program [.Const (.Data d)] fuel := by
  cases program with
  | Program ver body =>
    simp only [errorAt] at h
    have e := errorPersists _ n (fuel-n) h
    rw [Nat.add_sub_of_le enough] at e
    simp only [rejectedWithin, e]

def suffix (c : ScriptContext) : List Data :=
  match IsData.toData c.scriptContextTxInfo with
  | .Constr _ (_ :: _ :: _ :: rest) => rest
  | _ => []

def fields (o : TxOut) :=
  [IsData.toData o.txOutValue, IsData.toData o.txOutDatum, IsData.toData o.txOutReferenceScript]

def geometry (hash : ByteString) (c : ScriptContext) : Prop :=
  ∃ (own : TxInInfo) (other : List TxInInfo) (d : Data) (first : TxOut) (os : List TxOut),
    c.scriptContextScriptInfo = .SpendingScript own.txInInfoOutRef (some d) ∧
    c.scriptContextTxInfo.txInfoInputs = own :: other ∧
    c.scriptContextTxInfo.txInfoReferenceInputs = [] ∧
    own.txInInfoResolved.txOutAddress = ⟨.ScriptCredential hash, none⟩ ∧
    c.scriptContextTxInfo.txInfoOutputs = first :: os ∧
    (∃ asset ada qty, first.txOutValue = SpendingShape.outputValue asset ada qty) ∧
    ((∃ k, first.txOutAddress = ⟨.PubKeyCredential k, none⟩) ∨
       ∃ sc, first.txOutAddress = ⟨.ScriptCredential hash, sc⟩)

theorem covered (hash : ByteString) (p : TxM016.Leaves) :
    geometry hash (TxM016.spend hash p) := by
  rcases p with ⟨_, _, _, _, _, _, _, _, feeInput, outputs, _⟩
  cases outputs
  case' one first => cases first
  case' two first _ _ _ => cases first
  all_goals
    cases feeInput <;>
      refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ⟨_, _, _, rfl⟩, ?_⟩ <;>
      first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩

open CardanoLedgerApi.V2.Contexts (txInfoOutputsToListData)
open CardanoLedgerApi.V3.Contexts (txInfoInputsToListData)

theorem encoded (h : ByteString) (c : ScriptContext) (own : TxInInfo)
    (other : List TxInInfo) (d : Data) (first : TxOut) (os : List TxOut)
    (sp : c.scriptContextScriptInfo = .SpendingScript own.txInInfoOutRef (some d))
    (inputs : c.scriptContextTxInfo.txInfoInputs = own :: other)
    (refs : c.scriptContextTxInfo.txInfoReferenceInputs = [])
    (adr : own.txInInfoResolved.txOutAddress = ⟨.ScriptCredential h, none⟩)
    (outs : c.scriptContextTxInfo.txInfoOutputs = first :: os) :
    toTerm c = .Const (.Data (envelope h (IsData.toData own.txInInfoOutRef)
      c.scriptContextRedeemer d (fields own.txInInfoResolved)
      (txInfoInputsToListData other) (suffix c) (fields first) (txInfoOutputsToListData os)
      (IsData.toData first.txOutAddress.addressCredential)
      (IsData.toData first.txOutAddress.addressStakingCredential))) := by
  cases c
  rcases own with ⟨r, ⟨a, v, dt, sc⟩⟩
  dsimp only at *
  subst a
  rename_i info red purpose
  cases info
  dsimp only at *
  subst_vars
  rfl

end Formal.Universal.Properties.FirstOutput
