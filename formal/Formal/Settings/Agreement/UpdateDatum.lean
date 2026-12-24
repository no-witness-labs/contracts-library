import Formal.Settings.Agreement.Decoding
import Formal.Settings.Agreement.PendingPair

/-!
# SET-020: remaining constructor obligations

The raw-input claim below uses the pinned spend handler and the same
5,000,000-step limit as the other agreement proofs. Close is subject to
redeemer decoding only. The linked-output result uses separate ledger premises.
-/

set_option autoImplicit false

namespace Formal.Settings.Agreement.UpdateDatum

open PlutusCore.Data (Data)
open CardanoLedgerApi.V3 (ScriptContext TxOutRef Datum)
open Formal.Common (validatorRejects)
open Formal.Settings.Spec
open Formal.Settings.Script (spendValidator)
open Formal.Settings.TxBuilder (fixedParams)
open Formal.Settings.Agreement.Decoding
open Formal.Settings.Agreement.PendingPair

/-- Malformed constructors beyond the missing-field proofs. Propose has a
current value. Apply has at least three fields and a pending-value payload.
Nothing here assumes the handler accepts the transaction. -/
def RemainingConstructor (r : SpendRedeemer) (tag : Int) (fields : List Data) : Prop :=
  ¬ Common.DatumEncoding tag fields ∧
  match r, fields with
  | .propose _, _ :: _ => True
  | .apply _, _ :: .Constr _ (_ :: _) :: _ :: _ => True
  | _, _ => False

/-- This is exactly the undecodable update case outside `constructor_agrees`. -/
theorem remaining_iff {r : SpendRedeemer} {tag : Int} {fields : List Data} :
    RemainingConstructor r tag fields ↔
      datumOfData (.Constr tag fields) = none ∧ r ≠ .close ∧ ¬ MissingUpdateField r fields := by
  rw [Common.constructor_fails_iff]
  cases r with
  | close => simp [RemainingConstructor, MissingUpdateField]
  | propose i => cases fields <;> simp [RemainingConstructor, MissingUpdateField]
  | apply i =>
    rcases fields with _ | ⟨c, _ | ⟨n, _ | ⟨a, rest⟩⟩⟩
    case cons.cons.cons =>
      rcases n with ⟨t, _ | ⟨x, xs⟩⟩ | _ | _ | _ | _
      all_goals simp [RemainingConstructor, MissingUpdateField]
    all_goals simp [RemainingConstructor, MissingUpdateField]

/-- Proving rejection for the two remaining constructor families is necessary
and sufficient for the full SET-020 claim on arbitrary spending contexts. -/
theorem set020_iff_remaining :
    (∀ (ctx : ScriptContext) (ref : TxOutRef) (raw : Option Datum),
      ctx.scriptContextScriptInfo = .SpendingScript ref raw →
      (spendRedeemerOf ctx = none ∨
        (spendRedeemerOf ctx ≠ some .close ∧ spendDatumOf ctx = none)) →
      validatorRejects ctx spendValidator) ↔
    (∀ (ctx : ScriptContext) (ref : TxOutRef) (r : SpendRedeemer) (tag : Int) (fields : List Data),
      ctx.scriptContextScriptInfo = .SpendingScript ref (some (.Constr tag fields)) →
      spendRedeemerOf ctx = some r → RemainingConstructor r tag fields →
      validatorRejects ctx spendValidator) := by
  constructor
  · intro h ctx ref r tag fields hsi hr hrem
    obtain ⟨hd, hu, _⟩ := remaining_iff.mp hrem
    exact h ctx ref _ hsi (.inr ⟨by simpa [hr] using hu, by simpa [spendDatumOf, hsi] using hd⟩)
  · intro h ctx ref raw hsi hbad
    rcases hbad with hr | ⟨hu, hd⟩
    · exact reject_bad_redeemer hsi hr
    have hm : specAccepts fixedParams ctx = false :=
      Common.reject_malformed_spend hsi (.inl hd)
    by_cases hc : ∃ tag fields, raw = some (.Constr tag fields)
    · obtain ⟨tag, fields, rfl⟩ := hc
      cases hr : spendRedeemerOf ctx with
      | none => exact reject_bad_redeemer hsi hr
      | some r =>
        have hdec : datumOfData (.Constr tag fields) = none := by
          simpa [spendDatumOf, hsi] using hd
        by_cases hmiss : MissingUpdateField r fields
        · intro ha
          have hs := (constructor_agrees hsi hr hdec hmiss).1 ha
          simp [hm] at hs
        · exact h ctx ref r tag fields hsi hr
            (remaining_iff.mpr ⟨hdec, by simpa [hr] using hu, hmiss⟩)
    · have hnc : ∀ tag fields, raw ≠ some (.Constr tag fields) :=
        fun tag fields he => hc ⟨tag, fields, he⟩
      intro ha
      have hs := (decoding_agrees hsi (.inr ⟨hu, hnc⟩)).1 ha
      simp [hm] at hs

end Formal.Settings.Agreement.UpdateDatum
