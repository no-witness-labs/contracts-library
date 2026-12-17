import Blaster
import Formal.Settings.Experiments.ApplyFixture

namespace Formal.Settings.Experiments.ApplyCompiled

open CardanoLedgerApi.IsData.Class (IsData)
open CardanoLedgerApi.V1.Time (POSIXTimeRange)
open CardanoLedgerApi.V3 (ScriptHash)
open PlutusCore.Data (Data)
open Formal.Settings.Experiments.ApplyFixture
open Formal.Settings.Spec

/-- Unit termination of the pinned program on the authorized two-input Apply fixture. -/
def accepts (pending : Option Data) (deadline : Option Int) (range : POSIXTimeRange)
    (out : Data) : Prop :=
  let ctx := contextWithState policy pending deadline (IsData.toData range) out
  evaluate referenceScript ctx = some (.Halt (.VCon .Unit))

/-- The pending pair, deadline and continuation datum required by this Apply fixture. -/
def requirements (pending : Option Data) (deadline : Option Int) (range : POSIXTimeRange)
    (out : Data) : Prop :=
  match range.ivFrom, pending, deadline with
  | .FiniteLowerBound lower _, some value, some time =>
      time ≤ lower ∧ out = datumData ⟨value, none, none⟩
  | _, _, _ => False

private theorem error_iff_false {result : Option PlutusCore.UPLC.CekMachine.State}
    (h : result = some .Error) : (result = some (.Halt (.VCon .Unit))) ↔ False := by
  simp [h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Shared acceptance lemma for the compiled Apply fixture, bounded by `ApplyFixture.fuel`. -/
theorem acceptance_iff (pending : Option Data) (deadline : Option Int) (range : POSIXTimeRange)
    (out : Data) : accepts pending deadline range out ↔ requirements pending deadline range out := by
  rcases range with ⟨lower, upper⟩
  cases lower with
  | InfiniteLowerBound bound =>
    cases bound <;> exact error_iff_false (by rfl)
  | FiniteLowerBound time closed =>
    cases pending with
    | none => exact error_iff_false (by rfl)
    | some value =>
      cases deadline with
      | none => exact error_iff_false (by rfl)
      | some deadline => blaster

variable {pending : Option Data} {deadline : Option Int} {range : POSIXTimeRange} {out : Data}

/-- SET-001. Accepted Apply has a pending deadline and a finite lower bound at or after it. -/
theorem requires_deadline (h : accepts pending deadline range out) :
    ∃ time lower closed, deadline = some time ∧
      range.ivFrom = .FiniteLowerBound lower closed ∧ time ≤ lower := by
  have hr := (acceptance_iff ..).mp h
  cases pending <;> cases deadline <;> cases hl : range.ivFrom <;> simp_all [requirements]

/-- SET-002. The selected inline datum promotes the pending value and clears both pending fields. -/
theorem promotes_pending (h : accepts pending deadline range out) :
    ∃ value, pending = some value ∧ out = datumData ⟨value, none, none⟩ := by
  have hr := (acceptance_iff ..).mp h
  cases pending <;> cases deadline <;> cases hl : range.ivFrom <;> simp_all [requirements]

private theorem model_requires (policy : ScriptHash) (pending : Option Data) (deadline : Option Int)
    (range : POSIXTimeRange) (out : Data) :
    specAccepts parameters (contextWithState policy pending deadline (IsData.toData range) out) = true ↔
      requirements pending deadline range out := by
  let ctx := contextWithState policy pending deadline (IsData.toData range) out
  let own := (ctx.scriptContextTxInfo.txInfoInputs[0]'(Nat.zero_lt_succ 1)).txInInfoResolved
  have hown : ownInputOf ctx = some own := rfl
  have hdatum : spendDatumOf ctx = some ⟨.I 0, pending, deadline⟩ := by
    cases pending <;> cases deadline <;> rfl
  have hre : spendRedeemerOf ctx = some (.apply 0) := rfl
  have hauth : authorized parameters.applyAuth ctx.scriptContextTxInfo = true := rfl
  have hcont : continuationDatum own ctx.scriptContextTxInfo 0 = some out := by
    simp [continuationDatum, outputAt, own, ctx, contextWithState]
  have hvalid (value : Data) : parameters.validateDatum value = true := rfl
  have hdecode : (IsData.fromData (IsData.toData range) : Option POSIXTimeRange) = some range := by
    rcases range with ⟨(⟨l, _|_⟩ | ⟨_|_⟩), (⟨u, _|_⟩ | ⟨_|_⟩)⟩ <;> rfl
  have hnow : nowOf ctx.scriptContextTxInfo =
      match range.ivFrom with | .FiniteLowerBound t _ => some t | _ => none := by
    simp [nowOf, validityLowerBound, ctx, contextWithState, hdecode]
    cases range.ivFrom <;> rfl
  change specSpend parameters ctx = true ↔ _
  rw [specSpend, hown, hdatum, hre]
  cases hlow : range.ivFrom <;> cases pending <;> cases deadline <;>
    simp [requirements, spendOk, applyOk, hnow, hlow, hauth, hvalid, hcont]

/-- On this fixture the compiled script halts with unit exactly when the written model accepts. -/
theorem agrees_with_spec (pending : Option Data) (deadline : Option Int) (range : POSIXTimeRange)
    (out : Data) : accepts pending deadline range out ↔
      specAccepts parameters (contextWithState policy pending deadline (IsData.toData range) out) = true :=
  (acceptance_iff ..).trans (model_requires policy pending deadline range out).symm

#print axioms requires_deadline
#print axioms promotes_pending
#print axioms agrees_with_spec

end Formal.Settings.Experiments.ApplyCompiled
