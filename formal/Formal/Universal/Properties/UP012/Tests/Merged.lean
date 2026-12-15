import Formal.Universal.Properties.UP012.Definition
import Formal.Universal.TxModels.Definitions.TxM020

namespace Formal.Universal.Properties.UP012.Tests.Merged

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.ByteString (ByteString)
open Support (signatoriesOf withSignatories)
open Workflow (TargetDescription)
open TxModels
open TxM020 (Profile Leaves)

/-- Domains of the four previous registrations, after the outer V3 spending check. -/
def eligible (target : TargetDescription) : Profile → Prop
  | .claim | .cancel => target.isPinnedSpending Artifacts.LinearVesting.compiledPrograms = true
  | .keyDatum => Workflow.Preparation.Compatibility.check target TxM009.inputs = .ok ()
  | .shared => True

theorem admissionExact (target : TargetDescription) (part : Profile) :
    TxM020.skipReason part target = none ↔ eligible target part := by
  cases part with
  | claim | cancel => simp [TxM020.skipReason, eligible, TxM018.admitsVesting]
  | keyDatum =>
    cases h : Workflow.Preparation.Compatibility.check target TxM009.inputs <;>
      simp [TxM020.skipReason, eligible, h]
  | shared => exact iff_of_true rfl trivial

def specialised (hash : ByteString) : (part : Profile) → Leaves part → ScriptContext
  | .claim => TxM007.claim
  | .cancel => TxM008.cancel
  | .keyDatum => TxM009.spend
  | .shared => TxM016.spend hash

/-- Equality on every original leaf preserves the entire script context in
    both directions, including symbolic credentials on the one-signer profiles. -/
theorem contextExact (hash : ByteString) (part : Profile) :
    TxM020.spend hash part = specialised hash part := by
  cases part <;> rfl

theorem mutationExact (hash : ByteString) (part : Profile) (p : Leaves part) :
    let current := TxM020.spend hash part p
    let prior := specialised hash part p
    withSignatories current (signatoriesOf current).tail =
      withSignatories prior (signatoriesOf prior).tail := by
  cases part <;> rfl

structure Input (target : TargetDescription) where
  profile : Profile
  leaves : Leaves profile
  enabled : TxM020.skipReason profile target = none

def context {target} (hash : ByteString) (p : Input target) : ScriptContext :=
  TxM020.spend hash p.profile p.leaves

variable (target : TargetDescription) (hash : ByteString)
  (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop)

/-- Each profile retains both of its original goals at the same predicates. -/
theorem componentExact (part : Profile) :
    (statement valid accepts rejects (TxM020.spend hash part) ↔
      statement valid accepts rejects (specialised hash part)) ∧
    (applicability valid accepts (TxM020.spend hash part) ↔
      applicability valid accepts (specialised hash part)) := by
  cases part <;> exact ⟨Iff.rfl, Iff.rfl⟩

/-- The universal on the admitted union holds exactly when every admitted
    historical family satisfies its own guarded signer-removal obligation. -/
theorem propertyExact :
    statement valid accepts rejects (context (target := target) hash) ↔
      ∀ part, eligible target part → statement valid accepts rejects (specialised hash part) := by
  constructor
  · intro h part enabled p
    rw [← contextExact hash part]
    exact h ⟨part, p, (admissionExact target part).2 enabled⟩
  · rintro all ⟨part, p, enabled⟩
    have h := all part ((admissionExact target part).1 enabled)
    rw [← contextExact hash part] at h
    exact h p

/-- A witness to the union belongs to one particular profile. Each reported
    component still requires its own applicability proof. -/
theorem applicabilityExact :
    applicability valid accepts (context (target := target) hash) ↔
      ∃ part, eligible target part ∧ applicability valid accepts (specialised hash part) := by
  constructor
  · rintro ⟨⟨part, p, enabled⟩, witness⟩
    refine ⟨part, (admissionExact target part).1 enabled, ?_⟩
    rw [← contextExact hash part]
    exact ⟨p, witness⟩
  · rintro ⟨part, enabled, witness⟩
    rw [← contextExact hash part] at witness
    obtain ⟨p, h⟩ := witness
    exact ⟨⟨part, p, (admissionExact target part).2 enabled⟩, h⟩

end Formal.Universal.Properties.UP012.Tests.Merged
