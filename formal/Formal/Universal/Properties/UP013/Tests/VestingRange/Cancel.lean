import Formal.Universal.Properties.UP013.Tests.VestingAuthorization
import Formal.Universal.Properties.UP013.Tests.VestingRange.SignerSearch

/-! Compiled Cancel with an arbitrary signer list. Both runs spend the same fuel
in the key search; an accepted original leaves enough fuel for explicit rejection
after replacing the validity range. -/

namespace Formal.Universal.Properties.UP013.Tests.VestingRange.Cancel

open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open PlutusCore.UPLC.CekMachine (State)
open TxModels.TxM016 (Leaves)
open SharedVesting (Artifact start shared accepts rejects)
open Support (runFor)
open Composition (Prefix Dominates paired_prefix program_rejection accepted_runFor terminal_mono cutpoint)
open Signer (advance joinPrefix prefixOfAdvance cost membership result)
open SearchBridge (continuation searchAt searchState)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

/-- Raw Cancel input once the active locker field has decoded to a key. -/
def inputs (hash key : ByteString) (p : Leaves) (tag : Int) (benef : Data) (cs tail : List Data) :=
  shared hash {p with datum := .Constr tag (benef :: .Constr 0 (.B key :: cs) :: tail), redeemer := .Constr 1 []}
private def init (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int) (benef range : Data)
    (cs tail : List Data) := start a (withRange (inputs hash key p tag benef cs tail) range)

private def after (s : State) := (advance 532 s).getD .Error
private theorem traverses (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int) (benef range : Data)
    (cs tail : List Data) :
    let s := init a hash key p tag benef range cs tail
    advance 532 s = some (after s) := by
  cases a <;> rfl

private theorem enterMatch (a : Artifact) (hash key : ByteString) (p : Leaves) (t : Int) (f r : Data) (cs tail : List Data) :
    let pos := after (init a hash key p t f r cs tail)
    searchState pos key p.signers = pos := by
  cases a <;> rfl

private theorem reachesResult (a : Artifact) (hash key : ByteString) (p : Leaves) (t : Int) (f r : Data)
    (cs fields : List Data) :
    let s := init a hash key p t f r cs fields
    Prefix (532 + cost key p.signers) s (result (continuation (after s)) (membership key p.signers)) := by
  exact joinPrefix (prefixOfAdvance (traverses a hash key p t f r cs fields))
    (searchAt (enterMatch a hash key p t f r cs fields))

private def post (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int)
    (benef range : Data) (cs fields : List Data) (ok : Bool) :=
  result (continuation (after (init a hash key p tag benef range cs fields))) ok

private theorem falseError (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int)
    (benef range : Data) (cs fields : List Data) :
    runFor (post a hash key p tag benef range cs fields false) 400 = some .Error := by
  cases a <;> rfl

private theorem ordered (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int)
   (benef assets : Data) (cs fields : List Data) (s e r : Int) :
    runFor (post a hash key p tag benef rangeAlways cs (assets :: .I s :: .I e :: .I r :: fields) true) 354 = some .Error := by
  cases a
  all_goals
    cases h : decide (s < e) <;> vesting_guard h
    · rfl
    · cases k : decide (e < r) <;> vesting_guard k <;> rfl


private def originalRange (p : Leaves) : Data :=
  CardanoLedgerApi.IsData.Class.IsData.toData (CardanoLedgerApi.V1.Time.after p.validFrom)

private def isUnit : Option State → Bool
  | some (.Halt (.VCon .Unit)) => true
  | _ => false

private theorem byBoundary {s t : State} {n : Nat}
    (live : isUnit (runFor s n) = false) (err : runFor t (n + 1) = some .Error) : Dominates s t := by
  apply cutpoint _ err
  intro k lt accepts
  have atN := terminal_mono (accepted_runFor accepts) (by omega : k ≤ n)
  rw [atN] at live
  contradiction

private theorem impossibleOfError {s t : State} {n : Nat} (err : runFor s n = some .Error) :
    Dominates s t := by
  intro k accepts
  have h := terminal_mono err (Nat.le_max_left n k)
  have h' := terminal_mono (accepted_runFor accepts) (Nat.le_max_right n k)
  rw [h] at h'
  cases h'

private def lower (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int)
    (benef : Data) (cs fields : List Data) :=
  isUnit (runFor (post a hash key p tag benef (originalRange p) cs fields true) 353) = false

private theorem typedLower (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int)
    (benef assets : Data) (cs fields : List Data) (s e r : Int) :
    lower a hash key p tag benef cs (assets :: .I s :: .I e :: .I r :: fields) := by
  have obs : runFor (post a hash key p tag benef (originalRange p) cs
       (assets :: .I s :: .I e :: .I r :: fields) true) 353 =
       (if s < e ∧ e < r then none else some .Error) := by
    cases a
    all_goals
      cases h : decide (s < e) <;> vesting_guard h
      · simp only [of_decide_eq_false h, false_and, if_false]; rfl
      · cases k : decide (e < r) <;> vesting_guard k
        · simp only [of_decide_eq_false k, and_false, if_false]; rfl
        · simp only [of_decide_eq_true h, of_decide_eq_true k, and_self, if_true]; rfl
  unfold lower
  rw [obs]
  split <;> rfl

private def wins (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int)
    (benef : Data) (cs fields : List Data) (ok : Bool) : Prop :=
  Dominates (post a hash key p tag benef (originalRange p) cs fields ok)
    (post a hash key p tag benef rangeAlways cs fields ok)

local macro "bad" : tactic => `(tactic| (
  unfold wins
  apply impossibleOfError (n := 400)
  cases ‹Artifact› <;> rfl))

local macro "badOrder" ec:term : tactic => `(tactic| (
  unfold wins
  apply impossibleOfError (n := 400)
  cases ‹Artifact› <;> cases hg : decide $ec <;> vesting_guard hg <;> rfl))

private theorem allSuffixes (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int)
    (benef : Data) (cs fields : List Data) (ok : Bool) :
    wins a hash key p tag benef cs fields ok := by
  cases ok with
  | false => exact impossibleOfError (falseError ..)
  | true =>
    rcases fields with _ | ⟨assets, fields⟩
    · bad
    rcases fields with _ | ⟨s, fields⟩
    · bad
    cases s <;> try bad
    case I s =>
      rcases fields with _ | ⟨e, fields⟩
      · bad
      cases e <;> try bad
      case I e =>
        rcases fields with _ | ⟨r, tail⟩
        · badOrder (s < e)
        cases r <;> try (badOrder (s < e))
        case I r =>
          exact byBoundary (typedLower a hash key p tag benef assets cs tail s e r)
            (ordered a hash key p tag benef assets cs tail s e r)


/-- Acceptance of a keyed Cancel original at any CEK fuel implies explicit
rejection after the range change at that same fuel. -/
theorem rawRejects (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int) (other : Data)
    (cs fields : List Data) (fuel : Nat) :
    accepts a fuel (inputs hash key p tag other cs fields) →
    rejects a fuel (withRange (inputs hash key p tag other cs fields) rangeAlways) := by
  let c := inputs hash key p tag other cs fields
  have h : Dominates (start a c) (start a (withRange c rangeAlways)) :=
    paired_prefix (reachesResult a hash key p tag other (originalRange p) cs fields)
      (reachesResult a hash key p tag other rangeAlways cs fields)
      (allSuffixes a hash key p tag other cs fields (membership key p.signers))
  intro accepted
  apply program_rejection a.program [toTerm c] [toTerm (withRange c rangeAlways)] fuel _ accepted
  unfold start at h
  cases ep : a.program with
  | Program _ _ => simpa only [ep] using h

end Formal.Universal.Properties.UP013.Tests.VestingRange.Cancel
