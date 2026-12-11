import Formal.Universal.Support.Continuations
import Formal.Universal.Support.Execution
import Formal.Universal.TxModels.Definitions.TxM008
import Formal.Universal.TxModels.Definitions.TxM011

namespace Formal.Universal.Properties.Tests.ContinuationFamilies

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program Term Const)
open PlutusCore.UPLC.CekMachine
open Formal.Universal.Support (runFor rejectedWithin)
open Formal.Universal.Support.Continuations
open Formal.Universal.TxModels

theorem acceptance_excludes_rejection (program : Program) (args : List Term) (fuel : Nat)
    (accepted : cekExecuteProgram program args fuel = .Halt (.VCon Const.Unit)) :
    ¬ rejectedWithin program args fuel :=
  Formal.Universal.Support.acceptance_excludes_rejection program args fuel accepted

local macro "reduce_single_payout" : tactic =>
  `(tactic| (simp only [redirectContinuations, ownInput?, TxBuilder.Spend.context,
      TxBuilder.input, TxBuilder.toScript, TxBuilder.toKey, TxBuilder.scriptAddress,
      TxBuilder.keyAddress, List.find?_cons, beq_self_eq_true, withOutputs,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append]; try rfl))

theorem cancel_redirect (p : TxM008.CancelLeaves) :
    redirectContinuations (TxM008.cancel p) = TxM008.cancel p := by
  unfold TxM008.cancel
  reduce_single_payout

theorem one_input_redirect (hash : ByteString) (p : TxM010.Leaves) :
    redirectContinuations (TxM010.boundSpend hash p) = TxM010.boundSpend hash p := by
  unfold TxM010.boundSpend TxM009.spend
  reduce_single_payout

theorem wider_redirect (hash : ByteString) (p : TxM011.Leaves) :
    redirectContinuations (TxM011.widerSpend hash p) = TxM011.widerSpend hash p := by
  obtain ⟨base, addInput, extra⟩ := p
  cases addInput with
  | false => exact one_input_redirect hash base
  | true =>
    simp only [TxM011.widerSpend, TxM010.boundSpend, TxM009.spend, if_true]
    reduce_single_payout

end Formal.Universal.Properties.Tests.ContinuationFamilies
