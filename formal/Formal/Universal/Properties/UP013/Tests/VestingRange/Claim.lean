import Formal.Universal.Properties.UP013.Tests.VestingAuthorization
import Formal.Universal.Properties.UP013.Tests.VestingRange.SignerSearch

/-! Compiled Claim with an arbitrary signer list. A checked equality of the
own input references reaches the signer search. Both evaluations spend the
same fuel there; the two membership results cover every remaining input. -/

namespace Formal.Universal.Properties.UP013.Tests.VestingRange.Claim

open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open PlutusCore.UPLC.CekMachine (State)
open TxModels.TxM016 (Leaves)
open SharedVesting (Artifact start shared accepts rejects)
open Support (runFor)
open Composition (Prefix Dominates unitHalt cutpoint terminal_mono terminal_more accepted_runFor paired_prefix program_rejection)
open Signer (advance joinPrefix prefixOfAdvance membership result)
open SearchBridge (continuation searchState searchAt)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def inputs (hash key : ByteString) (p : Leaves) (tag : Int) (cs fields : List Data) :=
  shared hash {p with datum := .Constr tag (.Constr 0 (.B key :: cs) :: fields), redeemer := .Constr 0 []}
private def init (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int) (range : Data) (cs fields : List Data) :=
  start a (withRange (inputs hash key p tag cs fields) range)

/-- At the checked equality of the input with its own reference, both executions
    return true. Recover the continuation from the actual finite prefix. -/
private def matched (s : State) : State :=
  .Return (continuation ((advance 422 s).getD .Error)) (.VCon (.Bool true))

private def after (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int) (range : Data) (cs fields : List Data) :=
  (advance 286 (matched (init a hash key p tag range cs fields))).getD .Error


private theorem toMatched (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int) (range : Data) (cs fields : List Data) :
    let s := init a hash key p tag range cs fields
    advance 422 s = some (matched s) := by
  cases a
  all_goals
    change some (State.Return _ (.VCon (.Bool (_ == _)))) = some (State.Return _ (.VCon (.Bool true)))
    apply congrArg some
    apply congrArg (State.Return _)
    apply congrArg (fun b => PlutusCore.UPLC.CekValue.CekValue.VCon (.Bool b))
    exact beq_self_eq_true _

private theorem fromMatched (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int) (range : Data) (cs fields : List Data) :
    advance 286 (matched (init a hash key p tag range cs fields)) = some (after a hash key p tag range cs fields) := by
  cases a <;> rfl

private theorem traverses (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int) (range : Data) (cs fields : List Data) :
    Prefix 708 (init a hash key p tag range cs fields) (after a hash key p tag range cs fields) :=
  joinPrefix (prefixOfAdvance (toMatched a hash key p tag range cs fields))
    (prefixOfAdvance (fromMatched a hash key p tag range cs fields))

private theorem enterMatch (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int) (range : Data) (cs fields : List Data) :
    let pos := after a hash key p tag range cs fields
    searchState pos key p.signers = pos := by
  cases a <;> rfl

private def returnAt (a : Artifact) (hash key : ByteString) (p : Leaves) (t : Int)
    (range : Data) (cs fields : List Data) (b : Bool) : State :=
  result (continuation (after a hash key p t range cs fields)) b

private theorem compare {baseline mutation : State} {n : Nat}
    (low : runFor baseline n = none ∨ runFor baseline n = some .Error)
    (high : runFor mutation (n+1) = some .Error) : Dominates baseline mutation := by
  apply cutpoint _ high
  intro fuel early accepted
  have terminal := terminal_mono (accepted_runFor accepted) (Nat.lt_succ_iff.mp early)
  rcases low with h | h <;> rw [h] at terminal <;> cases terminal

private abbrev base (a : Artifact) (hash key : ByteString) (p : Leaves) (t : Int)
    (cs fields : List Data) (b : Bool) : State :=
  returnAt a hash key p t (inputs hash key p t cs fields).scriptContextTxInfo.txInfoValidRange cs fields b
private abbrev changed (a : Artifact) (hash key : ByteString) (p : Leaves) (t : Int)
    (cs fields : List Data) (b : Bool) : State :=
  returnAt a hash key p t rangeAlways cs fields b

private theorem denied (a : Artifact) (hash key : ByteString) (p : Leaves) (t : Int) (cs fields : List Data) :
    Dominates (base a hash key p t cs fields false) (changed a hash key p t cs fields false) := by
  apply compare (n := 164)
  · right; cases a <;> rfl
  · cases a <;> rfl

private theorem typed (a : Artifact) (hash key : ByteString) (p : Leaves) (t : Int)
    (cs tail : List Data) (other assets : Data) (s f : Int) :
    Dominates (base a hash key p t cs (other :: assets :: .I s :: .I f :: tail) true)
      (changed a hash key p t cs (other :: assets :: .I s :: .I f :: tail) true) := by
  apply compare (n := 164)
  · cases h : decide (s < f)
    · right; cases a <;> unfold base <;> vesting_guard h <;> rfl
    · left; cases a <;> unfold base <;> vesting_guard h <;> rfl
  · cases a <;> cases h : decide (s < f) <;> unfold changed <;> vesting_guard h <;> rfl

private theorem baseError {s t : PlutusCore.UPLC.CekMachine.State}
    (h : runFor s 165 = some .Error) : Dominates s t := by
  intro fuel accepted
  have val := terminal_more (accepted_runFor accepted) 165
  have err := terminal_more h fuel
  rw [Nat.add_comm] at err
  exact False.elim (by rw [val] at err; cases err)

local macro "closeRaw" : tactic => `(tactic| (apply baseError; cases ‹Artifact› <;> rfl))

private theorem allFields (a : Artifact) (hash key : ByteString) (p : Leaves) (t : Int)
    (cs fields : List Data) (b : Bool) :
    Dominates (base a hash key p t cs fields b) (changed a hash key p t cs fields b) := by
  cases b with
  | false => exact denied a hash key p t cs fields
  | true =>
    cases fields with
    | nil => closeRaw
    | cons other rest =>
      cases rest with
      | nil => closeRaw
      | cons assets times =>
        cases times with
        | nil => closeRaw
        | cons lo bounds =>
          cases bounds with
          | nil => cases lo <;> closeRaw
          | cons hi trailing =>
            cases lo with
            | Constr _ _ | Map _ | List _ | B _ => closeRaw
            | I s =>
              cases hi with
              | Constr _ _ | Map _ | List _ | B _ => closeRaw
              | I f => exact typed a hash key p t cs trailing other assets s f

/-- This comparison holds at every fuel, including a budget that runs out during
the arbitrary-length signer traversal. An unfinished original cannot be accepted. -/
private theorem dominates (a : Artifact) (hash key : ByteString) (p : Leaves)
    (tag : Int) (cs fields : List Data) :
    Dominates (start a (inputs hash key p tag cs fields))
      (start a (withRange (inputs hash key p tag cs fields) rangeAlways)) := by
  let original := (inputs hash key p tag cs fields).scriptContextTxInfo.txInfoValidRange
  change Dominates (init a hash key p tag original cs fields) (init a hash key p tag rangeAlways cs fields)
  apply paired_prefix (traverses a hash key p tag original cs fields) (traverses a hash key p tag rangeAlways cs fields)
  apply paired_prefix (searchAt (enterMatch a hash key p tag original cs fields))
    (searchAt (enterMatch a hash key p tag rangeAlways cs fields))
  exact allFields a hash key p tag cs fields (membership key p.signers)

theorem rawRejects (a : Artifact) (hash key : ByteString) (p : Leaves) (tag : Int)
    (cs fields : List Data) (fuel : Nat) :
    accepts a fuel (inputs hash key p tag cs fields) →
    rejects a fuel (withRange (inputs hash key p tag cs fields) rangeAlways) := by
  intro accepted
  let c := inputs hash key p tag cs fields
  apply program_rejection a.program [toTerm c] [toTerm (withRange c rangeAlways)] fuel _ accepted
  have h := dominates a hash key p tag cs fields
  unfold start at h
  cases ep : a.program with
  | Program _ _ => simpa only [ep] using h

end Formal.Universal.Properties.UP013.Tests.VestingRange.Claim
