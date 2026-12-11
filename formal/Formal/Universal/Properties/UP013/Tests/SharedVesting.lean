import Formal.Universal.Properties.UP013.Definition
import Formal.Universal.TxModels.Definitions.TxM018
import Formal.Universal.Support.Execution

namespace Formal.Universal.Properties.UP013.Tests.SharedVesting

open PlutusCore.Data (Data)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (State applyParams cekExecuteProgram initialState)
open CardanoLedgerApi.IsData.Class (toTerm)
open CardanoLedgerApi.V3 (ScriptContext validScriptContext)
open Formal.Universal.TxModels.TxM016 (Leaves)
open Support (ledgerFuel rejectedWithin runFor)

inductive Artifact where
  | reference
  | example

local macro "pinnedReference" : term => do
  let code := Lean.Syntax.mkStrLit TxModels.Artifacts.LinearVesting.referenceCompiledCode
  `(singleCborEncodedScriptFromHexM $code)

local macro "pinnedExample" : term => do
  let code := Lean.Syntax.mkStrLit TxModels.Artifacts.LinearVesting.aiken1121CompiledCode
  `(singleCborEncodedScriptFromHexM $code)

def Artifact.program : Artifact → Program
  | .reference => pinnedReference
  | .example => pinnedExample

def start (a : Artifact) (c : ScriptContext) : State :=
  let .Program _ body := a.program
  initialState (applyParams body [toTerm c])

def shared (hash : ByteString) (p : Leaves) := TxModels.TxM018.spend hash .shared p

set_option maxRecDepth 32768 in
/-- An unrecognized action reaches explicit error for every shared-model transaction,
    even if its validity range is replaced with arbitrary data. -/
theorem malformedError (a : Artifact) (hash : ByteString) (p : Leaves) (range : Data)
    (r : Data) (hc : r ≠ .Constr 0 []) (hx : r ≠ .Constr 1 []) :
    runFor (start a (withRange (shared hash {p with redeemer := r}) range)) 320 = some .Error := by
  cases r with
  | Constr tag fields =>
    cases tag with
    | negSucc i => cases a <;> rfl
    | ofNat n =>
      cases n with
      | zero =>
        cases fields with
        | nil => exact False.elim (hc rfl)
        | cons x xs => cases a <;> rfl
      | succ n =>
        cases n with
        | zero =>
          cases fields with
          | nil => exact False.elim (hx rfl)
          | cons x xs => cases a <;> rfl
        | succ n => cases a <;> rfl
  | Map xs => cases a <;> rfl
  | List xs => cases a <;> rfl
  | I n => cases a <;> rfl
  | B bytes => cases a <;> rfl

theorem errorPersists (s : State) (n extra : Nat)
    (h : runFor s n = some .Error) : runFor s (n + extra) = some .Error := by
  induction n generalizing s with
  | zero => cases s <;> simp_all only [Nat.zero_add, runFor] <;> contradiction
  | succ n ih => cases s <;> simp_all only [Nat.succ_add, runFor]

def accepts (a : Artifact) (fuel : Nat) (c : ScriptContext) : Prop :=
  cekExecuteProgram a.program [toTerm c] fuel = .Halt (.VCon .Unit)

def rejects (a : Artifact) (fuel : Nat) (c : ScriptContext) : Prop :=
  rejectedWithin a.program [toTerm c] fuel

/-- A checked explicit CEK error persists at a larger fuel allowance. -/
theorem rejectsOfError {a : Artifact} {c : ScriptContext} {n fuel : Nat}
    (h : runFor (start a c) n = some .Error) (enough : n ≤ fuel) : rejects a fuel c := by
  have err := errorPersists _ n (fuel - n) h
  rw [show n + (fuel - n) = fuel by omega] at err
  unfold rejects rejectedWithin
  unfold start at err
  cases eqn : a.program with
  | Program version body =>
    simp only [eqn] at err
    simp only [err]

theorem malformedRejects (a : Artifact) (hash : ByteString) (p : Leaves) (range : Data)
    (r : Data) (hc : r ≠ .Constr 0 []) (hx : r ≠ .Constr 1 [])
    (fuel : Nat) (enough : 320 ≤ fuel) :
    rejects a fuel (withRange (shared hash {p with redeemer := r}) range) :=
  rejectsOfError (malformedError a hash p range r hc hx) enough

theorem acceptedAction (a : Artifact) (hash : ByteString) (p : Leaves)
    (fuel : Nat) (enough : 320 ≤ fuel) (h : accepts a fuel (shared hash p)) :
    p.redeemer = .Constr 0 [] ∨ p.redeemer = .Constr 1 [] := by
  by_cases hc : p.redeemer = .Constr 0 []
  · exact .inl hc
  by_cases hx : p.redeemer = .Constr 1 []
  · exact .inr hx
  exact False.elim ((Support.acceptance_excludes_rejection _ _ _ h)
    (malformedRejects a hash p (shared hash p).scriptContextTxInfo.txInfoValidRange
      p.redeemer hc hx fuel enough))

/-- The two obligations still quantify over all other shared leaves, including
    arbitrary datums, signatories, values and output geometries. -/
theorem twoActions (a : Artifact) (hash : ByteString) :
    statement validScriptContext (accepts a ledgerFuel) (rejects a ledgerFuel) (shared hash) ↔
      (statement validScriptContext (accepts a ledgerFuel) (rejects a ledgerFuel)
        (fun p : Leaves => shared hash {p with redeemer := .Constr 0 []}) ∧
       statement validScriptContext (accepts a ledgerFuel) (rejects a ledgerFuel)
        (fun p : Leaves => shared hash {p with redeemer := .Constr 1 []})) := by
  constructor
  · intro allActions
    exact ⟨fun p => allActions _, fun p => allActions _⟩
  · rintro ⟨claim, cancel⟩ p valid accepted changed
    rcases acceptedAction a hash p ledgerFuel (by decide) accepted with hc | hx
    · have result := claim p
      simp only [← hc] at result
      exact result valid accepted changed
    · have result := cancel p
      simp only [← hx] at result
      exact result valid accepted changed

/-- A shared applicability witness must come from one of the two action families.
    The converse transfers that same witness and all its guards. -/
theorem applicabilityTwoActions (a : Artifact) (hash : ByteString) :
    applicability validScriptContext (accepts a ledgerFuel) (shared hash) ↔
      (applicability validScriptContext (accepts a ledgerFuel)
        (fun p : Leaves => shared hash {p with redeemer := .Constr 0 []}) ∨
       applicability validScriptContext (accepts a ledgerFuel)
        (fun p : Leaves => shared hash {p with redeemer := .Constr 1 []})) := by
  constructor
  · rintro ⟨p, hv, ha, hm⟩
    rcases acceptedAction a hash p ledgerFuel (by decide) ha with hc | hx
    · exact Or.inl ⟨p, by simpa only [← hc] using And.intro hv (And.intro ha hm)⟩
    · exact Or.inr ⟨p, by simpa only [← hx] using And.intro hv (And.intro ha hm)⟩
  · rintro (⟨p, hv, ha, hm⟩ | ⟨p, hv, ha, hm⟩)
    · exact ⟨{p with redeemer := .Constr 0 []}, hv, ha, hm⟩
    · exact ⟨{p with redeemer := .Constr 1 []}, hv, ha, hm⟩

end Formal.Universal.Properties.UP013.Tests.SharedVesting
