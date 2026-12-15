import Formal.Universal.Properties.UP013.VestingRange.SignerSearch
import Formal.Universal.TxModels.Definitions.TxM016
import Formal.Universal.TxModels.ContinuationGuards

/-! A sufficient redirect exclusion for programs with a signer search.
The proof uses the CEK prefix and cost lemmas from the vesting work.
Each transition, captured value and continuation is checked on the
actual program. The argument covers every signer list at the same fuel. -/

set_option autoImplicit false
namespace Formal.Universal.Properties.SignerLoop

open UP013.VestingRange
open Composition (Prefix Running accepted_runFor terminal_more unitHalt)
open Signer (advance prefixOfAdvance joinPrefix result membership cost)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.CekMachine (State step runSteps initialState applyParams cekExecuteProgram)
open CardanoLedgerApi.V1.Contexts (txInfoSignatoriesToListData)

/-- Only the current list argument is varied. The loop closure, continuation
    and all captured values come from the evaluated program. -/
def argument (s : State) (xs : List ByteString) : State :=
  match s with
  | .Eval k (.NonEmptyEnvironment e x _) t =>
    .Eval k (.NonEmptyEnvironment e x (.VCon (.ConstDataList (txInfoSignatoriesToListData xs)))) t
  | _ => .Error

def branch (s : State) (xs : List ByteString) (b : Bool) : State :=
  match advance 35 (argument s xs) with
  | some (.Return k _) => result k b
  | _ => .Error

def outcome (s : State) (b : Bool) : State :=
  match s with
  | .Eval k .. => result k b
  | _ => .Error

/-- Each equation is checked at the actual entry state, for every possible
    list. This handles variable capture layouts without naming any binder. -/
structure Steps (s : State) (key : ByteString) : Prop where
  empty : advance 16 (argument s []) = some (outcome s false)
  compare : ∀ x xs, advance 35 (argument s (x :: xs)) = some (branch s (x :: xs) (x == key))
  hit : ∀ x xs, advance 12 (branch s (x :: xs) true) = some (outcome s true)
  miss : ∀ x xs, advance 25 (branch s (x :: xs) false) = some (argument s xs)

theorem loop {s : State} {key : ByteString} (h : Steps s key) (xs : List ByteString) :
    Prefix (cost key xs) (argument s xs) (outcome s (membership key xs)) := by
  induction xs with
  | nil => exact prefixOfAdvance h.empty
  | cons x xs ih =>
    have cmp := h.compare x xs
    cases eq : x == key with
    | true =>
      rw [eq] at cmp
      simpa [cost, membership, eq] using
        joinPrefix (prefixOfAdvance cmp) (prefixOfAdvance (h.hit x xs))
    | false =>
      rw [eq] at cmp
      simpa [cost, membership, eq] using
        joinPrefix (joinPrefix (prefixOfAdvance cmp) (prefixOfAdvance (h.miss x xs))) ih

theorem elapsed {n : Nat} {s stop : State} (path : Prefix n s stop) (fuel : Nat) :
    runSteps default s fuel =
      if fuel < n then .Error else runSteps default stop (fuel - n) := by
  induction path generalizing fuel with
  | empty _ => simp
  | @next n s stop active _ ih =>
    cases fuel with
    | zero => cases s <;> simp_all only [Running, runSteps, Nat.zero_lt_succ, if_true]
    | succ fuel =>
      have first : runSteps default s (fuel + 1) = runSteps default (step default s) fuel := by
        cases s <;> simp_all only [Running, runSteps]
      rw [first, ih]
      simp only [Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]

theorem equal {n : Nat} {s t stop : State} (left : Prefix n s stop)
    (right : Prefix n t stop) (fuel : Nat) :
    runSteps default s fuel = runSteps default t fuel := by
  rw [elapsed left fuel, elapsed right fuel]

open PlutusCore.UPLC.Term (Program)
open PlutusCore.Data (Data)
open CardanoLedgerApi.V3 (TxOut ScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open Formal.Universal.TxModels.TxM016 (Leaves spend candidates)
open Formal.Universal.TxModels.ContinuationGuards (Unreachable)
open Formal.Universal.Support (runFor acceptance_excludes_rejection)
open Formal.Universal.Support.Continuations (withOutputs redirectContinuations ownInput?)

def init (prog : Program) (c : ScriptContext) : State :=
  let .Program _ body := prog
  initialState (applyParams body [toTerm c])

/-- Untrusted search on one representative. The full symbolic conditions below
    must be proved separately even when a loop looks familiar. -/
def search : Nat → Nat → State → Option Nat
  | 0, _, _ => none
  | n + 1, i, s =>
    match s with
    | .Eval _ _ (.Force (.Case (.Constr 0 [.Var _, .Delay (.Const (.Bool false)), .Delay _]) [.Var _])) => some i
    | .Eval .. | .Return .. => search n (i + 1) (step default s)
    | _ => none

def estimate (prog : Program) : Option Nat :=
  search 512 0 (init prog (spend "sample" (candidates[0]'(by decide))))

def walk : Nat → State → Nat × State
  | 0, s => (0, s)
  | n+1, s@(.Eval ..) | n+1, s@(.Return ..) =>
    let dest := walk n (step default s)
    (dest.1 + 1, dest.2)
  | _+1, s => (0, s)

theorem soundWalk (n : Nat) (s : State) :
    Prefix (walk n s).1 s (walk n s).2 := by
  induction n generalizing s with
  | zero => exact .empty s
  | succ n ih =>
    cases s with
    | Eval _ _ _ | Return _ _ => exact .next trivial (ih _)
    | Halt _ | Error => exact .empty _

def atLoop (n : Nat) (s : State) := (advance n s).getD .Error

def post (n : Nat) (s : State) (b : Bool) := outcome (atLoop n s) b

def start (prog : Program) (hash key : ByteString) (p : Leaves) (tag : Int)
    (tail : List Data) (outs : List TxOut) : State :=
  init prog (withOutputs (spend hash {p with datum := .Constr tag (.B key :: tail), redeemer := .Constr 0 []}) outs)

/-- A sufficient closed certificate. No program ID appears in this type.
    Early limits constrain only the search for an explicit malformed error
    and an equal residual. All claims retain the full common CEK allowance. -/
structure Certificate (prog : Program) (n m : Nat) : Prop where
  red : ∀ (hash : ByteString) (p : Leaves) (r : Data), r ≠ .Constr 0 [] →
    runFor (init prog (spend hash {p with redeemer := r})) 512 = some .Error
  dat : ∀ (hash : ByteString) (p : Leaves) (d : Data),
    (¬ ∃ (tag : Int) (key : ByteString) (tail : List Data), d = .Constr tag (.B key :: tail)) →
    runFor (init prog (spend hash {p with redeemer := .Constr 0 [], datum := d})) 512 = some .Error
  entry : ∀ hash key p tag tail outs,
    let s := start prog hash key p tag tail outs
    advance n s = some (atLoop n s) ∧
      argument (atLoop n s) p.signers = atLoop n s ∧ Steps (atLoop n s) key
  exits : ∀ hash key p tag tail outs b,
    walk m (post n (start prog hash key p tag tail outs) b) =
      walk m (post n (start prog hash key p tag tail []) b)

variable {prog : Program} {n m : Nat} (h : Certificate prog n m)

private theorem noUnit {s : State} {steps fuel : Nat}
    (err : runFor s steps = some .Error) (ok : runSteps default s fuel = unitHalt) : False := by
  have hp := terminal_more (accepted_runFor ok) steps
  have hn := terminal_more err fuel
  rw [Nat.add_comm] at hn
  rw [hp] at hn
  cases hn

include h

theorem recognized (hash : ByteString) (p : Leaves) (fuel : Nat)
    (ok : cekExecuteProgram prog [toTerm (spend hash p)] fuel = unitHalt) :
    ∃ (tag : Int) (key : ByteString) (tail : List Data), p.redeemer = .Constr 0 [] ∧ p.datum = .Constr tag (.B key :: tail) := by
  have run : runSteps default (init prog (spend hash p)) fuel = unitHalt := by
    cases prog; exact ok
  by_cases r : p.redeemer = .Constr 0 []
  · by_cases d : ∃ (tag : Int) (key : ByteString) (tail : List Data), p.datum = .Constr tag (.B key :: tail)
    · obtain ⟨tag, k, xs, hd⟩ := d
      exact ⟨tag, k, xs, r, hd⟩
    · have err := h.dat hash p p.datum d
      rw [← r] at err
      exact False.elim (noUnit err run)
  · exact False.elim (noUnit (h.red hash p p.redeemer r) run)

theorem reaches (hash key : ByteString) (p : Leaves) (tag : Int) (tail : List Data) (outs : List TxOut) :
    let dest := walk m (post n (start prog hash key p tag tail []) (membership key p.signers))
    Prefix (n + cost key p.signers + dest.1) (start prog hash key p tag tail outs) dest.2 := by
  dsimp only
  obtain ⟨entry, same, steps⟩ := h.entry hash key p tag tail outs
  rw [← h.exits hash key p tag tail outs]
  have path := loop steps p.signers
  rw [same] at path
  exact joinPrefix (joinPrefix (prefixOfAdvance entry) path) (soundWalk _ _)

theorem preserves (hash : ByteString) (fuel : Nat) (p : Leaves) (outs : List TxOut)
    (ok : cekExecuteProgram prog [toTerm (spend hash p)] fuel = unitHalt) :
    cekExecuteProgram prog [toTerm (withOutputs (spend hash p) outs)] fuel = unitHalt := by
  obtain ⟨tag, key, tail, red, dat⟩ := recognized h hash p fuel ok
  have unchanged : {p with datum := .Constr tag (.B key :: tail), redeemer := .Constr 0 []} = p := by
    rw [← red, ← dat]
  have eq := equal (reaches h hash key p tag tail (spend hash p).scriptContextTxInfo.txInfoOutputs)
    (reaches h hash key p tag tail outs) fuel
  unfold start at eq
  rw [unchanged] at eq
  cases prog
  exact eq.symm.trans ok

theorem unreachable (hash : ByteString) (fuel : Nat) :
    Unreachable prog fuel (spend hash) := by
  intro p accepted
  apply acceptance_excludes_rejection
  unfold redirectContinuations
  cases ownInput? (spend hash p) with
  | none => exact accepted
  | some _ => exact preserves h hash fuel p _ accepted

open Lean Elab Tactic Meta

/-- A guessed loop offset guides elaboration only. Every symbolic branch must
    prove definitional equality against the entire supplied program. -/
elab "proveSignerLoopExclusion " prog:term : tactic => do
  let probe ← elabTerm (← `(term| estimate $prog)) none
  let result ← whnf probe
  unless result.isAppOf ``Option.some do throwError "No supported loop detected"
  let some guess ← (evalNat result.appArg!).run
    | throwError "Cannot extract a loop offset"
  let n := Syntax.mkNumLit (toString guess)
  evalTactic (← `(tactic|
    (apply unreachable (prog := $prog) (n := $n) (m := 256)
     constructor
     · intro hash p r bad
       cases r with
       | Constr tag fields =>
         cases tag with
         | negSucc _ => rfl
         | ofNat t =>
           cases t with
           | zero => cases fields with
             | nil => exact False.elim (bad rfl)
             | cons _ _ => rfl
           | succ _ => rfl
       | Map _ | List _ | I _ | B _ => rfl
     · intro hash p d bad
       cases d with
       | Constr tag fields =>
         cases fields with
         | nil => rfl
         | cons x xs =>
           cases x with
           | B key => exact False.elim (bad ⟨tag, key, xs, rfl⟩)
           | Constr _ _ | Map _ | List _ | I _ => rfl
       | Map _ | List _ | I _ | B _ => rfl
     · intro hash key p tag tail outs
       exact ⟨rfl, rfl, rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩
     · intro hash key p tag tail outs b
       cases b with
       | false => rfl
       | true =>
         rcases p with ⟨_, _, _, _, _, _, _, _, fee, _, _⟩
         cases fee with
         | none => rfl
         | some pair => cases pair; rfl)))

end Formal.Universal.Properties.SignerLoop
