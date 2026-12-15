import Formal.Universal.TxModels.Definitions.TxM021

namespace Formal.Universal.Properties.Tests.ContinuationProfiles

open PlutusCore.ByteString (ByteString)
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

structure Input (target : TargetDescription) where
  part : Profile
  leaves : Leaves part
  enabled : part.action ∈ TxM019.actions target

def spend {target} (hash : ByteString) (p : Input target) := context hash p.part p.leaves

end Formal.Universal.Properties.Tests.ContinuationProfiles
