import Formal.Universal.Properties.UP012.Tests.SplitReuse

/-! Data-only controls with constant acceptance. Validity tests output width
    before and after the edit. The nonempty signer requirement remains. -/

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
  let alternate : SplitInputs.Leaves := ⟨TxM016.twoKeyPayments 5200000 200000 0 2000000,
    some ⟨ContinuationCheck.bytes 28 9, 1000000⟩⟩
  verifySplitWith (exact premises_apply _ _ _ alternate (by native_decide) rfl (by native_decide) (by native_decide))

-- Force the real fallback without a validator. Both messages must refer
-- to the tactic call so the workflow can attribute them to this declaration.
/--
@ +2:2...20
info: ✅ Valid
---
@ +2:2...20
warning: declaration uses 'blasterProven' (SMT-verified, no proof term)
-/
#guard_msgs (positions := true) in
example : True := by
  verifySplitSupport

end Formal.Universal.Properties.UP012.Tests.SplitControl
