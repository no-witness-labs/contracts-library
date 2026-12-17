import Formal.Universal.Properties.UP013.Tests.VestingAuthorization

namespace Formal.Universal.Properties.UP013.Tests.VestingUnsigned

open PlutusCore.Data (Data)
open PlutusCore.ByteString (ByteString)
open CardanoLedgerApi.V3 (validScriptContext)
open Formal.Universal.TxModels.TxM016 (Leaves)
open Support (ledgerFuel runFor)
open SharedVesting

/-- The shared model fixes withdrawals to empty. Setting signatories to empty
    removes the other possible source of vesting authorization. -/
def unsigned (hash : ByteString) (p : Leaves) := shared hash {p with signers := []}

private def errorsOn (a : Artifact) (hash : ByteString) (p : Leaves) (d r : Data) : Prop :=
  runFor (start a (unsigned hash {p with datum := d, redeemer := r})) 1200 = some .Error

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
set_option Elab.async false

variable (a : Artifact) (hash : ByteString) (p : Leaves)

private theorem cancelSlot (t : Int) (f cred : Data) (tail : List Data) :
    errorsOn a hash p (.Constr t (f :: cred :: tail)) (.Constr 1 []) := by
  cases cred with
  | Constr k args =>
    cases k with
    | negSucc i => cases a <;> rfl
    | ofNat n =>
      cases n with
      | succ i => cases a <;> rfl
      | zero =>
        cases args with
        | nil => cases a <;> rfl
        | cons first more => cases first <;> cases a <;> rfl
  | Map _ | List _ | I _ | B _ => cases a <;> rfl

private theorem cancel (d : Data) : errorsOn a hash p d (.Constr 1 []) := by
  cases d with
  | Constr t fields =>
    cases fields with
    | nil => cases a <;> rfl
    | cons x xs =>
      cases xs with
      | nil => cases a <;> rfl
      | cons cred tail => exact cancelSlot a hash p t x cred tail
  | Map _ | List _ | I _ | B _ => cases a <;> rfl

private theorem claimSlots (t : Int) (cred : Data) (tail : List Data) :
    errorsOn a hash p (.Constr t (cred :: tail)) (.Constr 0 []) := by
  cases cred with
  | Constr k args =>
    cases k with
    | negSucc i => cases a <;> unfold errorsOn <;> vesting_guard_refl <;> rfl
    | ofNat n =>
      cases n with
      | succ i => cases a <;> unfold errorsOn <;> vesting_guard_refl <;> rfl
      | zero =>
        cases args with
        | nil => cases a <;> unfold errorsOn <;> vesting_guard_refl <;> rfl
        | cons first more => cases first <;> cases a <;> unfold errorsOn <;> vesting_guard_refl <;> rfl
  | Map _ | List _ | I _ | B _ =>
    cases a <;> unfold errorsOn <;> vesting_guard_refl <;> rfl

private theorem claim (d : Data) : errorsOn a hash p d (.Constr 0 []) := by
  cases d with
  | Constr t fields =>
    cases fields with
    | nil => cases a <;> unfold errorsOn <;> vesting_guard_refl <;> rfl
    | cons cred tail => exact claimSlots a hash p t cred tail
  | Map _ | List _ | I _ | B _ =>
    cases a <;> unfold errorsOn <;> vesting_guard_refl <;> rfl

/-- An original spend without signers reaches a CEK error within 1,200 steps for
    either artifact, for every raw datum, redeemer and remaining shared leaf. -/
theorem unsignedError : runFor (start a (unsigned hash p)) 1200 = some .Error := by
  by_cases hc : p.redeemer = .Constr 0 []
  · have result := claim a hash p p.datum
    simpa only [← hc, errorsOn, unsigned] using result
  by_cases hx : p.redeemer = .Constr 1 []
  · have result := cancel a hash p p.datum
    simpa only [← hx, errorsOn, unsigned] using result
  have early := malformedError a hash {p with signers := []} (unsigned hash p).scriptContextTxInfo.txInfoValidRange
    p.redeemer hc hx
  exact errorPersists _ 320 880 early

theorem unsignedRejected : rejects a ledgerFuel (unsigned hash p) :=
  rejectsOfError (unsignedError a hash p) (by decide)

theorem unsignedCannotAccept : ¬ accepts a ledgerFuel (unsigned hash p) :=
  fun accepted => Support.acceptance_excludes_rejection _ _ _ accepted (unsignedRejected a hash p)

/-- A PASS on the unsigned conditional would be vacuous. -/
theorem unsignedNotApplicable : ¬ applicability validScriptContext (accepts a ledgerFuel) (unsigned hash) := by
  rintro ⟨q, _, accepted, _⟩
  exact unsignedCannotAccept a hash q accepted

private theorem hasSigner (accepted : accepts a ledgerFuel (shared hash p)) : p.signers ≠ [] := by
  intro empty
  have eq : unsigned hash p = shared hash p := by
    unfold unsigned
    rw [← empty]
  exact unsignedCannotAccept a hash p (eq.symm ▸ accepted)

def withSigner (hash : ByteString) (q : {p : Leaves // p.signers ≠ []}) := shared hash q.val

/-- The full registered shared claim reduces exactly to inputs with at least one signer. -/
theorem statementWithSigner :
    statement validScriptContext (accepts a ledgerFuel) (rejects a ledgerFuel) (shared hash) ↔
    statement validScriptContext (accepts a ledgerFuel) (rejects a ledgerFuel) (withSigner hash) := by
  constructor
  · intro all q
    exact all q.val
  · intro nonempty q hv ha hm
    exact nonempty ⟨q, hasSigner a hash q ha⟩ hv ha hm

theorem applicabilityWithSigner :
    applicability validScriptContext (accepts a ledgerFuel) (shared hash) ↔
    applicability validScriptContext (accepts a ledgerFuel) (withSigner hash) := by
  constructor
  · rintro ⟨q, hv, ha, hm⟩
    exact ⟨⟨q, hasSigner a hash q ha⟩, hv, ha, hm⟩
  · rintro ⟨q, witness⟩
    exact ⟨q.val, witness⟩

end Formal.Universal.Properties.UP013.Tests.VestingUnsigned
