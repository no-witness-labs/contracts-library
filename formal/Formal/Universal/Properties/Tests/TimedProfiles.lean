import Formal.Universal.TxModels.Definitions.TxM024
import Formal.Universal.Properties.UP012.Definition
import Formal.Universal.Properties.UP013.Definition

namespace Formal.Universal.Properties.Tests.TimedProfiles

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.ByteString (ByteString)
open Workflow (TargetDescription)
open TxModels TxModels.TxM024

theorem names :
    signerProfiles.map Profile.name = #["claim", "cancel", "keyDatum", "shared", "timed"] ∧
    rangeProfiles.map Profile.name = #["claim", "cancel", "shared", "timed"] := by decide

variable (t : TargetDescription) (hash : ByteString)

/-- Use the same filters as the generator after model admission. -/
def enabled (p : Profile) : Bool := appliesTo p t && (skipReason p t).isNone

def broad (t : TargetDescription) : Profile := if TxM018.admitsVesting t then .shared else .timed

/-- Exactly one broad profile per property. The narrow profiles keep their
    original order and eligibility, including the signer-only key datum. -/
theorem selection :
    signerProfiles.filter (enabled t) =
      (#[.claim, .cancel, .keyDatum].filter (fun p => (skipReason p t).isNone)) ++ #[broad t] ∧
    rangeProfiles.filter (enabled t) =
      (#[.claim, .cancel].filter (fun p => (skipReason p t).isNone)) ++ #[broad t] := by
  cases pin : TxM018.admitsVesting t <;>
    simp [signerProfiles, rangeProfiles, Array.filter, enabled, appliesTo, broad, pin,
      show skipReason .shared t = none from rfl,
      show skipReason .timed t = none from rfl]

theorem narrow :
    enabled t .claim = (TxM020.skipReason .claim t).isNone ∧
    enabled t .cancel = (TxM020.skipReason .cancel t).isNone ∧
    enabled t .keyDatum = (TxM020.skipReason .keyDatum t).isNone ∧
    spend hash .claim = TxM020.spend hash .claim ∧
    spend hash .cancel = TxM020.spend hash .cancel ∧
    spend hash .keyDatum = TxM020.spend hash .keyDatum ∧
    spend hash .shared = TxM020.spend hash .shared ∧
    spend hash .shared = TxM018.spend hash .shared ∧
    spend hash .claim = TxM018.spend hash .claim ∧
    spend hash .cancel = TxM018.spend hash .cancel ∧
    spend hash .timed = TxM023.spend hash :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def lift (p : TxM016.Leaves) : (pinned : Bool) → Leaves (if pinned then .shared else .timed)
  | true => p
  | false => ⟨p, none⟩

def embed (p : TxM016.Leaves) : Leaves (broad t) := lift p (TxM018.admitsVesting t)

theorem exactContext (p : TxM016.Leaves) :
    spend hash (broad t) (embed t p) = TxM016.spend hash p := by
  unfold embed broad
  cases TxM018.admitsVesting t <;> rfl

theorem unchanged {α : Type} (f : ScriptContext → α) (p : TxM016.Leaves) :
    f (spend hash (broad t) (embed t p)) = f (TxM016.spend hash p) :=
  congrArg f (exactContext t hash p)

variable (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop)

/-- Restriction of the wider statement preserves a refutation on the old
    domain. Applicability travels in the other direction. -/
theorem signer :
    (UP012.statement valid accepts rejects (spend hash (broad t)) →
      UP012.statement valid accepts rejects (TxM016.spend hash)) ∧
    (UP012.applicability valid accepts (TxM016.spend hash) →
      UP012.applicability valid accepts (spend hash (broad t))) := by
  constructor
  · intro all p
    simpa only [exactContext] using all (embed t p)
  · rintro ⟨p, witness⟩
    exact ⟨embed t p, by simpa only [exactContext] using witness⟩

theorem range :
    (UP013.statement valid accepts rejects (spend hash (broad t)) →
      UP013.statement valid accepts rejects (TxM016.spend hash)) ∧
    (UP013.applicability valid accepts (TxM016.spend hash) →
      UP013.applicability valid accepts (spend hash (broad t))) := by
  constructor
  · intro all p
    simpa only [exactContext] using all (embed t p)
  · rintro ⟨p, witness⟩
    exact ⟨embed t p, by simpa only [exactContext] using witness⟩

end Formal.Universal.Properties.Tests.TimedProfiles
