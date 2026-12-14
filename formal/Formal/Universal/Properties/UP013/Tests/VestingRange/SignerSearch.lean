import Formal.Universal.Properties.UP013.Tests.VestingRange.Composition
import PlutusCore.UPLC.BuiltinFunctions.ByteString

/-! Both vesting programs call a signer-list membership function. The certificate
counts its actual CEK steps and returns the Boolean result to the supplied
continuation. Applications establish the entry-state equality for each program. -/

namespace Formal.Universal.Properties.UP013.Tests.VestingRange.Signer
open Composition (Prefix Running)
open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open PlutusCore.UPLC.Term (Term BuiltinFun)
open PlutusCore.UPLC.CekValue (Environment CekValue)
open PlutusCore.UPLC.CekMachine (Stack State step)
open PlutusCore.UPLC.Builtins (ExpectedBuiltinArgs)

def advance : Nat → State → Option State
  | 0, s => some s
  | n+1, s@(.Eval ..) | n+1, s@(.Return ..) => advance n (step default s)
  | _+1, _ => none

theorem prefixOfAdvance {n : Nat} {s t : State} (h : advance n s = some t) : Prefix n s t := by
  induction n generalizing s with
  | zero => simp [advance] at h; subst t; constructor
  | succ n ih =>
    cases s <;> simp_all only [advance, reduceCtorEq]
    all_goals exact .next trivial (ih h)

theorem joinPrefix {n m s t u} (a : Prefix n s t) (b : Prefix m t u) : Prefix (n + m) s u := by
  induction a with
  | empty _ => simpa using b
  | next active _ ih =>
    rw [Nat.succ_add]
    exact .next active (ih b)

def ident (i : Nat) := "dbi_" ++ toString i
def var (i : Nat) : Term := .Var (ident i)
def recur : Term := .Apply (.Apply (var 22) (var 22)) (.Apply (var 1) (var 23))
def test : Term := .Apply (.Apply (.Builtin .EqualsByteString)
  (.Apply (.Builtin .UnBData) (.Apply (var 2) (var 23)))) (var 21)
def branch (cond yes no : Term) (choice : Nat) : Term :=
  .Force (.Case (.Constr 0 [cond, .Delay yes, .Delay no]) [var choice])
def body : Term := branch (var 23) (.Const (.Bool false)) (branch test (.Const (.Bool true)) recur 7) 4

def unary (b : BuiltinFun) : CekValue := .VBuiltin b [] (.One .ArgV)
def ternary (b : BuiltinFun) : CekValue := .VBuiltin b [] (.More .ArgV (.More .ArgV (.One .ArgV)))

/-- Slots outside the compiled loop's free variables can contain any CEK value. -/
structure Captures where
  below : Environment
  other : Nat → CekValue

def capturedValue (c : Captures) (needle : ByteString) : Nat → CekValue
  | 1 => unary .TailList
  | 2 => unary .HeadList
  | 4 => ternary .ChooseList
  | 7 => ternary .IfThenElse
  | 21 => .VCon (.ByteString needle)
  | n => c.other n

def bindings (c : Captures) (needle : ByteString) : Nat → Environment
  | 0 => c.below
  | n+1 => .NonEmptyEnvironment (bindings c needle n) (ident (n+1)) (capturedValue c needle (n+1))

def loopEnv (c : Captures) (needle : ByteString) (xs : List ByteString) : Environment :=
  let base := bindings c needle 21
  let self := CekValue.VLam (ident 22) (.Lam (ident 23) body) base
  .NonEmptyEnvironment (.NonEmptyEnvironment base (ident 22) self) (ident 23)
    (.VCon (.ConstDataList (CardanoLedgerApi.V1.Contexts.txInfoSignatoriesToListData xs)))

def entry (c : Captures) (k : Stack) (needle : ByteString) (xs : List ByteString) : State :=
  .Eval k (loopEnv c needle xs) body

def result (k : Stack) (b : Bool) : State := .Return k (.VCon (.Bool b))

def compared (k : Stack) (e : Environment) (b : Bool) : State :=
  .Return (.ConstructorArgument 0 [] [.Delay (.Const (.Bool true)), .Delay recur] e ::
           .CaseScrutinee [var 7] e :: .ForceFrame :: k) (.VCon (.Bool b))

set_option maxRecDepth 15000
set_option maxHeartbeats 2000000

theorem empty_advance (c k needle) :
    advance 16 (entry c k needle []) = some (result k false) := by rfl

theorem cmp_advance (c k needle h t) :
    advance 35 (entry c k needle (h::t)) =
      some (compared k (loopEnv c needle (h::t)) (h == needle)) := by rfl

theorem hit_advance (c k needle h t) :
    advance 12 (compared k (loopEnv c needle (h::t)) true) = some (result k true) := by rfl

theorem miss_advance (c k needle h t) :
    advance 25 (compared k (loopEnv c needle (h::t)) false) = some (entry c k needle t) := by rfl

def membership (needle : ByteString) : List ByteString → Bool
  | [] => false
  | h :: t => if h == needle then true else membership needle t

def cost (needle : ByteString) : List ByteString → Nat
  | [] => 16
  | h :: t => if h == needle then 47 else 60 + cost needle t

/-- Explicit CEK path for arbitrarily many signatories and an arbitrary continuation. -/
theorem search (c k needle xs) :
    Prefix (cost needle xs) (entry c k needle xs) (result k (membership needle xs)) := by
  induction xs with
  | nil => exact prefixOfAdvance (empty_advance c k needle)
  | cons h t ih =>
    have tested := cmp_advance c k needle h t
    cases eq : h == needle with
    | true =>
      rw [eq] at tested
      simpa [cost, membership, eq] using
        joinPrefix (prefixOfAdvance tested) (prefixOfAdvance (hit_advance c k needle h t))
    | false =>
      rw [eq] at tested
      simpa [cost, membership, eq] using
        joinPrefix (joinPrefix (prefixOfAdvance tested) (prefixOfAdvance (miss_advance c k needle h t))) ih

end Formal.Universal.Properties.UP013.Tests.VestingRange.Signer

namespace Formal.Universal.Properties.UP013.Tests.VestingRange.SearchBridge
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.CekMachine (State Stack)
open PlutusCore.UPLC.CekValue (Environment CekValue)
open Composition (Prefix Dominates)
open Signer (entry result cost membership Captures)

/-- A total projection. The entry equality below checks that the full state really
    has the required environment, continuation and term before applying the lemma. -/
def continuation : State → Stack
  | .Eval k .. | .Return k _ => k
  | _ => []

private def environment : State → Environment
  | .Eval _ e _ => e
  | _ => .EmptyEnvironment

private def dropEnv : Nat → Environment → Environment
  | 0, e => e
  | n+1, .NonEmptyEnvironment e _ _ => dropEnv n e
  | _+1, .EmptyEnvironment => .EmptyEnvironment

private def headValue : Environment → CekValue
  | .NonEmptyEnvironment _ _ v => v
  | .EmptyEnvironment => .VCon .Unit

/-- Recover the captured values for the entry-state equality checked by `searchAt`. -/
def captures (base : Environment) : Captures :=
  ⟨dropEnv 21 base, fun n => headValue (dropEnv (21 - n) base)⟩

def searchState (s : State) (key : ByteString) (xs : List ByteString) : State :=
  entry (captures (dropEnv 2 (environment s))) (continuation s) key xs

theorem searchAt {s : State} {key : ByteString} {xs : List ByteString}
    (h : searchState s key xs = s) :
    Prefix (cost key xs) s (result (continuation s) (membership key xs)) :=
  h ▸ Signer.search (captures (dropEnv 2 (environment s))) (continuation s) key xs

end Formal.Universal.Properties.UP013.Tests.VestingRange.SearchBridge
