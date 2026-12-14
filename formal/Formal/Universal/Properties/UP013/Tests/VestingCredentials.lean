import Formal.Universal.Properties.UP013.Tests.VestingAuthorization

namespace Formal.Universal.Properties.UP013.Tests.VestingCredentials

open PlutusCore.Data (Data)
open PlutusCore.ByteString (ByteString)
open Formal.Universal.TxModels.TxM016 (Leaves)
open Support (runFor ledgerFuel)
open SharedVesting (Artifact shared start accepts rejects rejectsOfError twoActions)
open VestingAuthorization (Action)
open CardanoLedgerApi.V3 (validScriptContext)

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
set_option Elab.async false

/-- A usable key credential has tag zero and a leading byte string. Additional
    fields stay in scope, matching the compiled decoder. -/
private def keyOf : Data → Option ByteString
  | .Constr 0 (.B key :: _) => some key
  | _ => none

/-- Claim reads the beneficiary in the first datum field, Cancel the locker in the second. -/
def activeKey? (action : Action) : Data → Option ByteString
  | .Constr _ (head :: tail) =>
    match action with
    | .claim => keyOf head
    | .cancel => tail.head?.bind keyOf
  | _ => none

def KeyShape (action : Action) (d : Data) (key : ByteString) : Prop :=
  match action with
  | .claim => ∃ t cs tail, d = .Constr t (.Constr 0 (.B key :: cs) :: tail)
  | .cancel => ∃ t first cs tail, d = .Constr t (first :: .Constr 0 (.B key :: cs) :: tail)

-- Introduce the shape of a credential before distinguishing its location.
private theorem invertCredential (c : Data) (key : ByteString)
    (h : activeKey? .claim (.Constr 0 [c]) = some key) :
    ∃ cs, c = .Constr 0 (.B key :: cs) := by
  cases c with
  | Map _ | List _ | B _ | I _ => cases h
  | Constr t args =>
    cases t with
    | negSucc _ => cases h
    | ofNat n =>
      cases n with
      | succ _ => cases h
      | zero =>
        cases args with
        | nil => cases h
        | cons field tail =>
          cases field with
          | Constr _ _ | Map _ | List _ | I _ => cases h
          | B actual =>
            have same : actual = key := Option.some.inj h
            exact ⟨tail, by rw [same]; rfl⟩

theorem keyShapeOf (action : Action) (d : Data) (key : ByteString)
    (present : activeKey? action d = some key) : KeyShape action d key := by
  cases d with
  | Map _ | List _ | B _ | I _ => cases action <;> cases present
  | Constr t fields =>
    cases fields with
    | nil => cases action <;> cases present
    | cons first tail =>
      cases action with
      | claim =>
        obtain ⟨cs, h⟩ := invertCredential first key present
        exact ⟨t, cs, tail, by rw [h]⟩
      | cancel =>
        cases tail with
        | nil => cases present
        | cons cred rest =>
          obtain ⟨cs, h⟩ := invertCredential cred key present
          exact ⟨t, first, cs, rest, by rw [h]⟩

def redeemer : Action → Data
  | .claim => .Constr 0 []
  | .cancel => .Constr 1 []

def ctx (hash : ByteString) (p : Leaves) (action : Action) (d : Data) :=
  shared hash {p with redeemer := redeemer action, datum := d}
private def early (pin : Artifact) (hash : ByteString) (p : Leaves) (range : Data) (action : Action) (d : Data) :=
  runFor (start pin (withRange (ctx hash p action d) range)) 1100 = some .Error

variable (pin : Artifact) (hash : ByteString) (p : Leaves) (range : Data)

-- Both programs can return early on malformed input even before the Claim
-- own-input lookup. Where that lookup runs, its serialized references coincide.
local macro "checkEarly" : tactic =>
  `(tactic| first | rfl | (unfold early; vesting_guard_refl; rfl))

private theorem noKeyClaimSlot (t : Int) (cred : Data) (tail : List Data) (hk : keyOf cred = none) :
    early pin hash p range .claim (.Constr t (cred :: tail)) := by
  cases cred with
  | Map _ | List _ | I _ | B _ => cases pin <;> checkEarly
  | Constr tag args =>
    cases tag with
    | negSucc _ => cases pin <;> checkEarly
    | ofNat n =>
      cases n with
      | succ _ => cases pin <;> checkEarly
      | zero =>
        cases args with
        | nil => cases pin <;> checkEarly
        | cons a _ => cases a with
          | Constr _ _ | Map _ | List _ | I _ => cases pin <;> checkEarly
          | B _ => cases hk

private theorem noKeyCancelSlot (t : Int) (first cred : Data) (tail : List Data) (hk : keyOf cred = none) :
    early pin hash p range .cancel (.Constr t (first :: cred :: tail)) := by
  cases cred with
  | Map _ | List _ | I _ | B _ => cases pin <;> checkEarly
  | Constr tag args =>
    cases tag with
    | negSucc _ => cases pin <;> checkEarly
    | ofNat n =>
      cases n with
      | succ _ => cases pin <;> checkEarly
      | zero =>
        cases args with
        | nil => cases pin <;> checkEarly
        | cons a _ => cases a with
          | Constr _ _ | Map _ | List _ | I _ => cases pin <;> checkEarly
          | B _ => cases hk

/-- A missing or non-key active credential reaches explicit error within 1,100
    steps for every hash, range and choice of the remaining transaction leaves. -/
theorem noKeyError (action : Action) (d : Data) (hk : activeKey? action d = none) :
    runFor (start pin (withRange (ctx hash p action d) range)) 1100 = some .Error := by
  change early pin hash p range action d
  cases d with
  | Map _ | List _ | I _ | B _ => cases action <;> cases pin <;> checkEarly
  | Constr t fields =>
    cases fields with
    | nil => cases action <;> cases pin <;> checkEarly
    | cons head tail =>
      cases action with
      | claim => exact noKeyClaimSlot pin hash p range t head tail hk
      | cancel =>
        cases tail with
        | nil => cases pin <;> checkEarly
        | cons cred rest => exact noKeyCancelSlot pin hash p range t head cred rest hk

/-- An unusable active credential rejects at the registered fuel. This includes
    script credentials because the shared model has no withdrawals. -/
theorem noKeyRejects (pin : Artifact) (hash : ByteString) (p : Leaves) (range : Data)
    (action : Action) (d : Data) (hk : activeKey? action d = none) :
    rejects pin ledgerFuel (withRange (ctx hash p action d) range) :=
  rejectsOfError (noKeyError pin hash p range action d hk) (by decide)

theorem acceptedHasKey (pin : Artifact) (hash : ByteString) (p : Leaves) (action : Action) (d : Data)
    (accepted : accepts pin ledgerFuel (ctx hash p action d)) :
    ∃ key, activeKey? action d = some key := by
  cases ha : activeKey? action d with
  | some k => exact ⟨k, rfl⟩
  | none =>
    exact False.elim ((Support.acceptance_excludes_rejection _ _ _ accepted)
      (noKeyRejects pin hash p (ctx hash p action d).scriptContextTxInfo.txInfoValidRange action d ha))

def actionProblem (pin : Artifact) (hash : ByteString) (action : Action) : Prop :=
  ∀ p : Leaves, (∃ key, activeKey? action p.datum = some key) →
    validScriptContext (ctx hash p action p.datum) = true →
    accepts pin ledgerFuel (ctx hash p action p.datum) →
    validScriptContext (withRange (ctx hash p action p.datum) rangeAlways) = true →
    rejects pin ledgerFuel (withRange (ctx hash p action p.datum) rangeAlways)

theorem keyedActionsExact (pin : Artifact) (hash : ByteString) :
    statement validScriptContext (accepts pin ledgerFuel) (rejects pin ledgerFuel) (shared hash) ↔
      actionProblem pin hash .claim ∧ actionProblem pin hash .cancel := by
  rw [twoActions]
  constructor
  · rintro ⟨claim, cancel⟩
    exact ⟨fun p _ => claim p, fun p _ => cancel p⟩
  · rintro ⟨claim, cancel⟩
    exact ⟨fun p hv ha hm => claim p (acceptedHasKey _ _ _ .claim _ ha) hv ha hm,
            fun p hv ha hm => cancel p (acceptedHasKey _ _ _ .cancel _ ha) hv ha hm⟩

end Formal.Universal.Properties.UP013.Tests.VestingCredentials
