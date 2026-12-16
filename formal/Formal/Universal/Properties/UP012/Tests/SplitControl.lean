import Formal.Universal.Properties.UP012.Tests.SplitReuse

/-! A data-only control. Acceptance here is constant so the guard only tests
    output width, independently of any program. -/

namespace Formal.Universal.Properties.UP012.Tests.SplitControl

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.CekMachine (State)
open TxModels
open Support (outputsOf)

private def three (c : ScriptContext) := (outputsOf c).length == 3
private def always (_ : ScriptContext) : Prop :=
  State.Halt (.VCon .Unit) = State.Halt (.VCon .Unit)

theorem oldUnavailable (hash : ByteString) : ¬ applicability three always (TxM016.spend hash) := by
  rintro ⟨⟨_, _, _, _, _, _, _, _, _ | fee, _ | _, _⟩, w, _⟩ <;> cases w

theorem splitAvailable : applicability three always (SplitInputs.spend "") := by
  unfold applicability
  fail_if_success reuseSplitWitness
  trySplitWitness
  trivial

/-- A different split is still in scope after both finite attempts miss. -/
private def other (c : ScriptContext) :=
  three c && decide ((outputsOf c)[2]? =
    some (TxBuilder.toKey (ContinuationCheck.bytes 28 9) (TxBuilder.ada 1000000)))

theorem otherAvailable : applicability other always (SplitInputs.spend "") := by
  unfold applicability
  fail_if_success trySplitWitness
  exact premises_apply _ _ _ ⟨TxM016.twoKeyPayments 5200000 200000 0 2000000,
    some ⟨ContinuationCheck.bytes 28 9, 1000000⟩⟩
    (by native_decide) rfl (by native_decide) (by native_decide)

end Formal.Universal.Properties.UP012.Tests.SplitControl
