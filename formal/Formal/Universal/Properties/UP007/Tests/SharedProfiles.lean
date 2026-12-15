import Formal.Universal.Properties.UP007.Run
import Formal.Universal.Properties.UP007.Tests.ContinuationFamilies
import Formal.Universal.TxModels.Definitions.TxM022

namespace Formal.Universal.Properties.UP007.Tests.SharedProfiles

open CardanoLedgerApi.V3 (ScriptContext StakingCredential)
open PlutusCore.ByteString (ByteString)
open Support.Continuations
open Workflow (TargetDescription)
open Workflow.Declarative (Model)
open TxModels
open TxM022 (Profile context)
open Formal.Universal.Properties.Tests.ContinuationProfiles (profile actionExact)

variable (target : TargetDescription) (hash : ByteString)

/-- The generated plan filters out the other route, retaining only the
    matching TxM-021 profile names or one shared spending profile. -/
theorem selectedNames (model : Model) :
    ((run.components model).filter (fun c => c.appliesTo target)).map (·.name) =
      if (TxM019.actions target).isEmpty then #["shared"] else
        (TxM021.profiles.filter (fun p => (TxM019.actions target).contains p.action)).map (·.name) := by
  simp only [run, ContinuationRun.sharedComponents, ContinuationRun.components,
    Array.filter_push, Array.filter_map, apply_ite (Array.map _), Array.map_push, Array.map_map]
  let names := (TxM021.profiles.filter (fun p => (TxM019.actions target).contains p.action)).map (·.name)
  change (if (TxM019.actions target).isEmpty then names.push "shared" else names) = _
  by_cases h : (TxM019.actions target).isEmpty
  · rw [if_pos h, if_pos h]
    have none : TxM021.profiles.filter (fun p => (TxM019.actions target).contains p.action) = #[] := by
      apply Array.filter_eq_empty_iff.mpr
      simp [Array.isEmpty_iff.mp h]
    unfold names
    rw [none]
    rfl
  · rw [if_neg h, if_neg h]

def eligible {A : Type} : Profile A → Prop
  | .pinned p => p.action ∈ TxM019.actions target
  | .shared => (TxM019.actions target).isEmpty

/-- Admitted targets always select a family. This says nothing about the
    existence of a valid transaction satisfying the five guards. -/
theorem covered : ∃ (A : Type) (part : Profile A), eligible target part := by
  cases h : (TxM019.actions target).isEmpty with
  | true => exact ⟨_, .shared, h⟩
  | false =>
    obtain ⟨action, member⟩ := Array.isEmpty_eq_false_iff_exists_mem.mp h
    exact ⟨_, .pinned (profile action), show (profile action).action ∈ _ from (actionExact action).symm ▸ member⟩

def source {A : Type} : Profile A → A → ScriptContext
  | .pinned part => TxM021.context hash part
  | .shared => TxM016.spend hash

theorem contextExact {A : Type} (part : Profile A) :
    context hash part = source hash part := by
  cases part <;> rfl

theorem mutationExact {A : Type} (part : Profile A) (p : A) (sc : Option StakingCredential) :
    let before := source hash part p
    let after := context hash part p
    redirectContinuations after = redirectContinuations before ∧
    firstContinuation? after = firstContinuation? before ∧
    ContinuationFamilies.replaceStake after sc = ContinuationFamilies.replaceStake before sc := by
  dsimp only
  rw [contextExact]
  exact ⟨rfl, rfl, rfl⟩

inductive Input (t : TargetDescription) where
  | pinned (p : TxM021.Profile) (enabled : eligible t (.pinned p)) (leaves : TxM021.Leaves p)
  | shared (enabled : eligible t .shared) (leaves : TxM016.Leaves)

def spend {t : TargetDescription} : Input t → ScriptContext
  | .pinned p _ leaves => context hash (.pinned p) leaves
  | .shared _ leaves => context hash .shared leaves

variable (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop)

/-- On a given target, check the whole of each selected domain. -/
theorem propertyExact :
    statement valid accepts rejects (spend (t := target) hash) ↔
      ∀ (A : Type) (part : Profile A), eligible target part →
        statement valid accepts rejects (source hash part) := by
  constructor
  · intro all A part enabled
    rw [← contextExact]
    cases part with
    | pinned p => exact fun leaves => all (.pinned p enabled leaves)
    | shared => exact fun leaves => all (.shared enabled leaves)
  · intro each p
    cases p with
    | pinned part enabled leaves => exact each _ (.pinned part) enabled leaves
    | shared enabled leaves => exact each _ .shared enabled leaves

/-- A profile's own leaves and replacement must witness all five premises. -/
theorem applicabilityExact {A : Type} (part : Profile A) :
    applicability valid accepts rejects
      (fun p : { _p : A // eligible target part } => context hash part p.val) ↔
    eligible target part ∧ applicability valid accepts rejects (source hash part) := by
  rw [contextExact]
  constructor
  · rintro ⟨⟨p, enabled⟩, sc, h⟩
    exact ⟨enabled, p, sc, h⟩
  · rintro ⟨enabled, p, sc, h⟩
    exact ⟨⟨p, enabled⟩, sc, h⟩

end Formal.Universal.Properties.UP007.Tests.SharedProfiles
