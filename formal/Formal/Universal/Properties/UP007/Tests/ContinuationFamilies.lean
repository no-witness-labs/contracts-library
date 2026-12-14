import Formal.Universal.Properties.UP007.Definition
import Formal.Universal.TxModels.Definitions.TxM021

namespace Formal.Universal.Properties.UP007.Tests.ContinuationFamilies

open CardanoLedgerApi.V3 (ScriptContext StakingCredential)
open PlutusCore.ByteString (ByteString)
open Formal.Universal.Support.Continuations
open Formal.Universal.Workflow (TargetDescription)
open Formal.Universal.TxModels
open TxM021 (Profile Leaves context)

def profile : TxM019.Action → Profile
  | .spend => .spend
  | .claim => .claim
  | .cancel => .cancel
  | .indexed => .indexed
  | .unordered => .unordered
  | .update => .update
  | .ratify => .ratify
  | .rotate => .rotate

theorem profileCoverage (part : Profile) : part ∈ TxM021.profiles := by
  cases part <;> decide

/-- Every earlier action still has a registered profile on exactly the same pins. -/
theorem actionExact (a : TxM019.Action) :
    (profile a).action = a := by
  cases a <;> rfl

private def embedRotate (p : TxM014.Leaves) : TxM021.Rotate :=
  let key : Nat → ByteString := fun n => ⟨String.mk (List.replicate 28 (Char.ofNat n))⟩
  let next := SpendingShape.Destination.continuation
    (.Constr 0 [.B p.successorFirst, .B p.successorSecond, .B p.successorThird])
  let payout := SpendingShape.Destination.key p.payoutKey
  { first := key 3, second := key 4, third := key 5, outgoing := key 4, incoming := key 6
    signers := [key 3, key 4, key 5, key 6]
    outputs := if p.payoutFirst then .two payout (5000000 - p.continuationAda) 0 next
      else .two next p.continuationAda 0 payout }

def embed : (a : TxM019.Action) → TxM019.Leaves a → Leaves (profile a)
  | .rotate => embedRotate
  | .spend | .claim | .cancel | .indexed | .unordered | .update | .ratify => id

/-- Covers all earlier inputs, including both Rotate orders, arbitrary successor
    keys, and the full historical Claim family with its symbolic script credential. -/
theorem contextExact (hash : ByteString) (a : TxM019.Action) (p : TxM019.Leaves a) :
    context hash (profile a) (embed a p) = TxM019.context hash a p := by
  cases a <;> rfl

theorem claimExact (hash : ByteString) : context hash .claim = TxM007.claim := rfl

/-- The second Claim profile also contains every Claim whose script is the selected hash. -/
theorem claimWideExact (hash : ByteString) (p : TxM007.ClaimLeaves) (bound : p.script = hash) :
    context hash .claimWide (p, (TxM018.vestingClaim p).outputs) = TxM007.claim p := by
  subst hash
  rfl

def replaceStake (ctx : ScriptContext) (sc : Option StakingCredential) :=
  changeContinuation ctx fun o =>
    { o with txOutAddress := { o.txOutAddress with addressStakingCredential := sc } }

/-- All matching outputs are redirected, while the replacement changes only the first. -/
theorem mutationExact (hash : ByteString) (a : TxM019.Action) (p : TxM019.Leaves a)
    (sc : Option StakingCredential) :
    let before := TxM019.context hash a p
    let after := context hash (profile a) (embed a p)
    redirectContinuations after = redirectContinuations before ∧
    firstContinuation? after = firstContinuation? before ∧
    replaceStake after sc = replaceStake before sc := by
  dsimp only
  rw [contextExact]
  exact ⟨rfl, rfl, rfl⟩

structure Input (target : TargetDescription) where
  part : Profile
  leaves : Leaves part
  enabled : part.action ∈ TxM019.actions target

def spend {target} (hash : ByteString) (p : Input target) := context hash p.part p.leaves

variable (target : TargetDescription) (hash : ByteString)
    (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop)

/-- The union requires the same guarded universal on each enabled profile. -/
theorem propertyExact :
    statement valid accepts rejects (spend (target := target) hash) ↔
      ∀ part ∈ TxM021.profiles, Profile.action part ∈ TxM019.actions target →
        statement valid accepts rejects (context hash part) := by
  constructor
  · exact fun h part _ enabled p => h ⟨part, p, enabled⟩
  · exact fun h p => h p.part (profileCoverage p.part) p.enabled p.leaves

/-- Support is local to one profile. Preserve the transaction and the replacement
    credential together, even when two profiles refer to the same action. -/
theorem applicabilityExact (part : Profile) :
    applicability valid accepts rejects
      (fun p : {p : Input target // p.part = part} => spend hash p.val) ↔
    part.action ∈ TxM019.actions target ∧
      applicability valid accepts rejects (context hash part) := by
  constructor
  · rintro ⟨⟨⟨_, p, enabled⟩, rfl⟩, sc, guards⟩
    exact ⟨enabled, p, sc, guards⟩
  · rintro ⟨enabled, p, sc, guards⟩
    exact ⟨⟨⟨part, p, enabled⟩, rfl⟩, sc, guards⟩

end Formal.Universal.Properties.UP007.Tests.ContinuationFamilies
