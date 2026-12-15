import Formal.Universal.Properties.ContinuationRun
import Formal.Universal.Properties.Tests.ContinuationProfiles
import Formal.Universal.TxModels.Definitions.TxM022

namespace Formal.Universal.Properties.Tests.SharedProfiles

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.ByteString (ByteString)
open Workflow (TargetDescription)
open TxModels
open TxM022 (Profile context)
open ContinuationProfiles (profile actionExact)

variable (target : TargetDescription) (hash : ByteString)

def names : Array String :=
  if (TxM019.actions target).isEmpty then #["shared"] else
    (TxM021.profiles.filter (fun p => (TxM019.actions target).contains p.action)).map (·.name)

/-- A program selects its pinned action profiles or just the shared spending profile. -/
theorem selected (statement applicability : Lean.Name) :
    ((ContinuationRun.sharedComponents statement applicability).filter
      (fun c => c.appliesTo target)).map (·.name) = names target := by
  simp only [names, ContinuationRun.sharedComponents, ContinuationRun.components,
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
    existence of a valid transaction satisfying the property guards. -/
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

inductive Input (t : TargetDescription) where
  | pinned (p : TxM021.Profile) (enabled : eligible t (.pinned p)) (leaves : TxM021.Leaves p)
  | shared (enabled : eligible t .shared) (leaves : TxM016.Leaves)

def spend {t : TargetDescription} : Input t → ScriptContext
  | .pinned p _ leaves => context hash (.pinned p) leaves
  | .shared _ leaves => context hash .shared leaves

/-- Keep the original leaf type for each eligible profile. -/
def input {t : TargetDescription} {A : Type} (part : Profile A)
    (enabled : eligible t part) (p : A) : Input t :=
  match part with
  | .pinned q => .pinned q enabled p
  | .shared => .shared enabled p

theorem spendInput {A : Type} (part : Profile A) (enabled : eligible target part) (p : A) :
    spend hash (input part enabled p) = source hash part p := by
  cases part <;> rfl

theorem allInputs (rule : Input target → Prop) :
    (∀ p, rule p) ↔ ∀ (A : Type) (part : Profile A) (enabled : eligible target part)
      (p : A), rule (input part enabled p) := by
  constructor
  · exact fun all _ part enabled p => all (input part enabled p)
  · rintro each (⟨part, enabled, p⟩ | ⟨enabled, p⟩)
    · exact each _ (.pinned part) enabled p
    · exact each _ .shared enabled p

end Formal.Universal.Properties.Tests.SharedProfiles
