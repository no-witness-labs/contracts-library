import Formal.Universal.Properties.UP013.Tests.VestingUnsigned
import Formal.Universal.Properties.UP013.Tests.VestingFirstSigner

namespace Formal.Universal.Properties.UP013.Tests.VestingResidual

open CardanoLedgerApi.V3 (validScriptContext)
open PlutusCore.ByteString (ByteString)
open TxModels.TxM016 (Leaves candidates)
open SharedVesting (Artifact shared start accepts rejects rejectsOfError acceptedAction)
open VestingAuthorization (targetHash unitOfBool)
open VestingRange (Action)
open VestingCredentials (activeKey? acceptedHasKey redeemer)
open VestingFirstSigner (firstSignerRejects)
open Support (ledgerFuel runFor)

/-- The recognized action selects a key-shaped credential. The first signer exists
    and differs from the active key; membership in the remaining signers is open. -/
def Remaining (p : Leaves) : Prop :=
  ∃ (action : Action) (key first : ByteString) (tail : List ByteString),
    p.redeemer = redeemer action ∧ activeKey? action p.datum = some key ∧
      p.signers = first :: tail ∧ first ≠ key

def residual (hash : ByteString) (p : {p : Leaves // Remaining p}) := shared hash p.val

theorem exactResidual (a : Artifact) (hash : ByteString) :
    statement validScriptContext (accepts a ledgerFuel) (rejects a ledgerFuel) (shared hash) ↔
      statement validScriptContext (accepts a ledgerFuel) (rejects a ledgerFuel) (residual hash) := by
  constructor
  · intro all p
    exact all p.val
  · intro remaining p hv ha hm
    cases hs : p.signers with
    | nil =>
      have eq : VestingUnsigned.unsigned hash p = shared hash p := by
        unfold VestingUnsigned.unsigned
        rw [← hs]
      exact False.elim (VestingUnsigned.unsignedCannotAccept a hash p (eq.symm ▸ ha))
    | cons first tail =>
      have atAction (action : Action) (hr : p.redeemer = redeemer action) :
          rejects a ledgerFuel (withRange (shared hash p) rangeAlways) := by
        have eq : VestingCredentials.ctx hash p action p.datum = shared hash p := by
          change shared hash {p with redeemer := redeemer action, datum := p.datum} = _
          rw [← hr]
        obtain ⟨key, hk⟩ := acceptedHasKey a hash p action p.datum (eq.symm ▸ ha)
        by_cases he : first = key
        · exact firstSignerRejects a hash p action key tail hr hk (he ▸ hs)
        · exact remaining ⟨p, action, key, first, tail, hr, hk, hs, he⟩ hv ha hm
      rcases acceptedAction a hash p ledgerFuel (by decide) ha with hc | hx
      · exact atAction .claim hc
      · exact atAction .cancel hx

private def bytes (n : Nat) : ByteString := ⟨String.mk (List.replicate 28 (Char.ofNat n))⟩

private def witness (action : Action) : Leaves :=
  let p := match action with
    | .claim => candidates[1]'(by decide)
    | .cancel => candidates[2]'(by decide)
  {p with signers := bytes 2 :: p.signers}

private theorem outside (action : Action) : Remaining (witness action) := by
  cases action with
  | claim => exact ⟨.claim, bytes 3, bytes 2, [bytes 3], rfl, rfl, rfl, by native_decide⟩
  | cancel => exact ⟨.cancel, bytes 4, bytes 2, [bytes 4], rfl, rfl, rfl, by native_decide⟩

/-- Claim and Cancel each have an original accepted spend in the residual, for
    each real compiled program. The replacement is also model-valid. -/
theorem laterSignerApplicable (a : Artifact) (action : Action) :
    applicability validScriptContext (accepts a ledgerFuel)
      (fun p : {p : Leaves // Remaining p ∧ p.redeemer = redeemer action} =>
        shared (targetHash a) p.val) := by
  refine ⟨⟨witness action, outside action, by cases action <;> rfl⟩, ?_⟩
  cases a <;> cases action <;>
    exact ⟨by native_decide, unitOfBool _ (by native_decide), by native_decide⟩

private def isError : Option PlutusCore.UPLC.CekMachine.State → Bool
  | some .Error => true
  | _ => false

private theorem errorOfBool (outcome : Option PlutusCore.UPLC.CekMachine.State) (h : isError outcome = true) :
    outcome = some .Error := by
  unfold isError at h
  split at h <;> first | rfl | contradiction

/-- An explicit rejection for each of these same four concrete mutations. -/
theorem laterSignerWitnessRejects (a : Artifact) (action : Action) :
    rejects a ledgerFuel (withRange (shared (targetHash a) (witness action)) rangeAlways) := by
  apply rejectsOfError (n := 1500) _ (by decide)
  cases a <;> cases action <;> exact errorOfBool _ (by native_decide)

/-- The published later-signer control supplies a separately checked applicable
    shared transaction at each actual target hash. -/
theorem sharedRangeApplicable (a : Artifact) :
    applicability validScriptContext (accepts a ledgerFuel) (shared (targetHash a)) := by
  obtain ⟨p, valid, accepted, changed⟩ := laterSignerApplicable a .claim
  exact ⟨p.val, valid, accepted, changed⟩

end Formal.Universal.Properties.UP013.Tests.VestingResidual
