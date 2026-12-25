import Formal.Universal.Properties.UP013.VestingRange.Credentials
import Formal.Universal.Properties.UP013.Tests.VestingAuthorization

namespace Formal.Universal.Properties.UP013.Tests.VestingFirstSigner

open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open TxModels.TxM016 (Leaves)
open SharedVesting (Artifact start shared rejects rejectsOfError)
open Support (ledgerFuel runFor)
open VestingAuthorization (keyFirstError)
open VestingRange (Action)
open VestingCredentials (activeKey? redeemer keyShapeOf)

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
set_option Elab.async false

/-- Claim with a first-signer beneficiary. All fields after that credential are raw. -/
private def rawClaim (hash : ByteString) (p : Leaves) (tag : Int) (key : ByteString)
    (credTail tail : List Data) :=
  shared hash {p with
    datum := .Constr tag (.Constr 0 (.B key :: credTail) :: tail)
    redeemer := .Constr 0 [], signers := key :: p.signers}

private abbrev rawError (a : Artifact) (hash : ByteString) (p : Leaves) (tag : Int)
    (key : ByteString) (credTail tail : List Data) :=
  runFor (start a (withRange (rawClaim hash p tag key credTail tail) rangeAlways)) 1100 = some .Error

local macro "checkRawClaim" : tactic =>
  `(tactic| (cases ‹Artifact› <;> unfold rawError <;> first
    | (vesting_guard_refl; first | rfl | (vesting_guard_refl; rfl)) | rfl))

private theorem rawClaimError (a : Artifact) (hash : ByteString) (p : Leaves) (tag : Int) (key : ByteString)
    (credTail tail : List Data) : rawError a hash p tag key credTail tail := by
  cases tail with
  | nil => checkRawClaim
  | cons other rest =>
    cases rest with
    | nil => checkRawClaim
    | cons assets times =>
      cases times with
      | nil => checkRawClaim
      | cons lo bounds =>
        cases bounds with
        | nil => cases lo <;> checkRawClaim
        | cons hi trailing =>
          cases lo with
          | Constr _ _ | Map _ | List _ | B _ => checkRawClaim
          | I s =>
            cases hi with
            | Constr _ _ | Map _ | List _ | B _ => checkRawClaim
            | I f =>
              exact keyFirstError a hash .claim
                ⟨p, key, tag, other, assets, credTail, trailing, s, f, 0⟩

private def rawCancel (hash key : ByteString) (p : Leaves) (tag : Int) (other : Data) (cs fields : List Data) :=
  shared hash { p with
    datum := .Constr tag (other :: .Constr 0 (.B key :: cs) :: fields)
    redeemer := .Constr 1 [], signers := key :: p.signers }

private abbrev cancelError (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int) (other : Data) (cs fields : List Data) :=
  runFor (start a (withRange (rawCancel hash key p tag other cs fields) rangeAlways)) 933 = some .Error

local macro "clearKey" : tactic => `(tactic| (unfold cancelError; cases ‹Artifact› <;> vesting_guard_refl))

theorem rawCancelError (a : Artifact) (hash key : ByteString) (p : Leaves)
    (tag : Int) (other : Data) (cs fields : List Data) :
    cancelError a hash key p tag other cs fields := by
  rcases fields with _ | ⟨assets, fields⟩
  · clearKey <;> rfl
  rcases fields with _ | ⟨s, fields⟩
  · clearKey <;> rfl
  cases s <;> try (clearKey <;> rfl)
  case I s =>
    rcases fields with _ | ⟨e, fields⟩
    · clearKey <;> rfl
    cases e <;> try (clearKey <;> rfl)
    case I e =>
      rcases fields with _ | ⟨r, tail⟩
      · clearKey <;> cases h : decide (s < e) <;> vesting_guard h <;> rfl
      cases r <;> try (clearKey <;> cases h : decide (s < e) <;> vesting_guard h <;> rfl)
      case I r =>
        exact keyFirstError a hash .cancel ⟨p, key, tag, other, assets, cs, tail, s, e, r⟩

/-- If the decoded action key occurs first, the fully unbounded mutation explicitly
    rejects, including for incomplete or malformed fields after the credential. -/
theorem firstSignerRejects (a : Artifact) (hash : ByteString) (p : Leaves)
    (action : Action) (key : ByteString) (tail : List ByteString)
    (hr : p.redeemer = redeemer action) (hk : activeKey? action p.datum = some key)
    (hs : p.signers = key :: tail) :
    rejects a ledgerFuel (withRange (shared hash p) rangeAlways) := by
  have shape := keyShapeOf action p.datum key hk
  cases action with
  | claim =>
    obtain ⟨tag, cs, rest, hd⟩ := shape
    change p.redeemer = .Constr 0 [] at hr
    have eq : rawClaim hash {p with signers := tail} tag key cs rest = shared hash p := by
      unfold rawClaim
      change shared hash
        {p with
          datum := .Constr tag (.Constr 0 (.B key :: cs) :: rest)
          redeemer := .Constr 0 []
          signers := key :: tail} = _
      rw [← hd, ← hr, ← hs]
    rw [← eq]
    exact rejectsOfError (rawClaimError a hash {p with signers := tail} tag key cs rest) (by decide)
  | cancel =>
    obtain ⟨tag, other, cs, rest, hd⟩ := shape
    change p.redeemer = .Constr 1 [] at hr
    have eq : rawCancel hash key {p with signers := tail} tag other cs rest = shared hash p := by
      unfold rawCancel
      change shared hash
        {p with
          datum := .Constr tag (other :: .Constr 0 (.B key :: cs) :: rest)
          redeemer := .Constr 1 []
          signers := key :: tail} = _
      rw [← hd, ← hr, ← hs]
    rw [← eq]
    exact rejectsOfError (rawCancelError a hash key {p with signers := tail} tag other cs rest) (by decide)

end Formal.Universal.Properties.UP013.Tests.VestingFirstSigner
