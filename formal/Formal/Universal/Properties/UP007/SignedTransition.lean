import Formal.Universal.Properties.UP007.HeadStake
import Formal.Universal.Properties.SignerLoop

/-! A sufficient execution pattern for a two-action spend. One action compares
the first address with the input script address. The other pays a key.
Both actions traverse the same signer loop before inspecting the address.

All offsets below are proposed CEK cut points. The caller must prove every
transition for the supplied program, including rejection of malformed data.
None of these offsets changes the fuel in the property. -/

set_option autoImplicit false

namespace Formal.Universal.Properties.UP007.SignedTransition

open HeadStake
open UP013.VestingRange
open Composition (Prefix unitHalt)
open Signer (advance prefixOfAdvance membership result)
open SignerLoop (argument Steps outcome loop elapsed)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (State runSteps step)
open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open CardanoLedgerApi.V3 (StakingCredential)
open Support (runFor)

inductive Mode | progress | finish

def Mode.red : Mode → Data
  | .progress => .Constr 0 []
  | .finish => .Constr 1 []

def Mode.offset : Mode → Nat
  | .progress => 383
  | .finish => 406

/-- Only fields actually read by the program are constrained. The constructor
    tag, queue representation and all remaining fields stay arbitrary. -/
structure Input where
  mode : Mode
  tag : Int
  signer : ByteString
  queue : Data
  amount : Int
  rest : List Data

def Input.datum (i : Input) : Data :=
  .Constr i.tag (.B i.signer :: i.queue :: .I i.amount :: i.rest)

def initial (p : Program) (f : Frame) (i : Input) (a : Data) (os : List Data) :=
  start p f i.mode.red i.datum a os

def answer (s : State) (n : Nat) (b : Bool) :=
  result (SearchBridge.continuation ((advance n s).getD .Error)) b

def reference (m : Mode) (s : State) := answer s m.offset true
def entry (s : State) := (advance 103 (answer s 52 true)).getD .Error
def found (s : State) := result (SearchBridge.continuation (entry s))
def paid (s : State) := answer (found s true) 91
def clean (s : State) := answer (paid s true) 47
def address (s : State) := answer s 134
def payee (s : State) := answer s 170
def datum (s : State) := answer (payee s true) 45

/-- The two executions must reach the same signer comparison, and every
    failing branch must explicitly error. The signer cost depends on the list. -/
structure Common (f : Frame) (i : Input) (s : State) : Prop where
  referenceTest : advance i.mode.offset s = some (answer s i.mode.offset (f.ref == f.ref))
  amountTest : let r := reference i.mode s
               advance 52 r = some (answer r 52 (decide (0 < i.amount)))
  low : runFor (answer (reference i.mode s) 52 false) 40 = some .Error
  enters : let r := reference i.mode s
           advance 103 (answer r 52 true) = some (entry r)
  search : Steps (entry (reference i.mode s)) i.signer
  original : let q := entry (reference i.mode s)
             argument q f.signers = q
  resume : ∀ b, outcome (entry (reference i.mode s)) b = found (reference i.mode s) b
  absent : runFor (found (reference i.mode s) false) 40 = some .Error
  valueTest : let r := reference i.mode s
              advance 91 (found r true) = some (paid r (f.value == f.ownValue))
  unpaid : runFor (paid (reference i.mode s) false) 40 = some .Error
  scriptTest : let r := reference i.mode s
               advance 47 (paid r true) = some (clean r (f.refScript == Data.Constr 1 []))
  hasScript : runFor (clean (reference i.mode s) false) 40 = some .Error

def ready (m : Mode) (s : State) := clean (reference m s) true

structure Progress (h : ByteString) (a : Data) (s : State) : Prop where
  test : advance 134 s = some (address s (a == script h none))
  miss : advance 25 (address s false) = some .Error
  busy : advance 25 (address s true) = some ((advance 25 (address s true)).getD .Error)

structure Finish (f : Frame) (k : ByteString) (a : Data) (s : State) : Prop where
  test : advance 170 s = some (payee s (a == key k))
  miss : runFor (payee s false) 25 = some .Error
  output : advance 45 (payee s true) = some (datum s (f.outDatum == Data.Constr 0 []))
  endState : ∀ b, advance 13 (datum s b) = some (if b then unitHalt else .Error)

/-- The certificate has no validator identity or assumption of typed inputs. -/
structure Paths (p : Program) : Prop where
  badAction : ∀ f red dat a os, (¬ ∃ m : Mode, red = m.red) →
    runFor (start p f red dat a os) 320 = some .Error
  badDatum : ∀ f (m : Mode) dat a os,
    (¬ ∃ t k q n tail, dat = Data.Constr t (.B k :: q :: .I n :: tail)) →
    runFor (start p f m.red dat a os) 600 = some .Error
  common : ∀ f i a os, Common f i (initial p f i a os)
  badProgress : ∀ (f : Frame) (i : Input) a os, i.mode = .progress → (∀ xs, i.queue ≠ .List xs) →
    runFor (ready .progress (initial p f i a os)) 135 = some .Error
  progress : ∀ (f : Frame) (i : Input) a os, i.mode = .progress → ∀ xs, i.queue = .List xs →
    Progress f.h a (ready .progress (initial p f i a os))
  badFinish : ∀ (f : Frame) (i : Input) a os, i.mode = .finish → i.queue ≠ .List [] →
    runFor (ready .finish (initial p f i a os)) 228 = some .Error
  finish : ∀ (f : Frame) (i : Input) a os, i.mode = .finish → i.queue = .List [] →
    Finish f i.signer a (ready .finish (initial p f i a os))

private theorem transferStep {s t expected : State}
    (l : Composition.Running s) (r : Composition.Running t)
    (rest : transfer (step default s) (step default t) expected) : transfer s t expected := by
  intro fuel
  cases fuel with
  | zero => cases s <;> simp_all [Composition.Running, runSteps, unitHalt]
  | succ n =>
    have h := rest n
    cases s <;> cases t <;> simp only [Composition.Running] at l r <;> first | contradiction | exact h

private theorem paired {n : Nat} {s t s' t' expected : State}
    (a : Prefix n s s') (b : Prefix n t t') (rest : transfer s' t' expected) :
    transfer s t expected := by
  induction a generalizing t with
  | empty _ => cases b; exact rest
  | next ra _ ih =>
    cases b with
    | next rb rem => exact transferStep ra rb (ih rem rest)

private theorem contradicts {s : State} {n fuel : Nat} (fail : runFor s n = some .Error)
    (acc : runSteps default s fuel = unitHalt) : False := by
  have a := Composition.accepted_runFor acc
  have b := Composition.terminal_more fail fuel
  have c := Composition.terminal_more a n
  rw [Nat.add_comm] at c
  rw [b] at c
  cases c

theorem impossible {s t expected : State} {n : Nat} (fail : runFor s n = some .Error) :
    transfer s t expected :=
  fun _ acc => False.elim (contradicts fail acc)

private theorem cannotAccept {s t expected : State} {n : Nat}
    (fail : Prefix n s .Error) : transfer s t expected := by
  intro fuel acc
  rw [elapsed fail fuel] at acc
  split at acc
  · cases acc
  · exact False.elim (contradicts (s := .Error) (n := 0) rfl acc)

variable {f : Frame} {i : Input} {s t : State}

private theorem Common.refOK (c : Common f i s) :
    Prefix i.mode.offset s (reference i.mode s) := by
  have h := c.referenceTest
  rw [beq_self_eq_true] at h
  exact prefixOfAdvance h

private theorem Common.searchPath (c : Common f i s) :
    let r := reference i.mode s
    Prefix (Signer.cost i.signer f.signers) (entry r) (found r (membership i.signer f.signers)) := by
  have h := loop c.search f.signers
  rw [c.original, c.resume] at h
  exact h

/-- The signer list determines the common cost up to the value test. The
    funding input and the output tail may differ between the two frames. -/
private theorem Common.atValue {g : Frame} (l : Common f i s) (r : Common g i t)
    (same : f.signers = g.signers) {expected : State}
    (after : f.value = f.ownValue →
      transfer (paid (reference i.mode s) true)
        (paid (reference i.mode t) (g.value == g.ownValue)) expected) : transfer s t expected := by
  apply paired l.refOK r.refOK
  apply paired (prefixOfAdvance l.amountTest) (prefixOfAdvance r.amountTest)
  cases decide (0 < i.amount)
  · exact impossible l.low
  apply paired (prefixOfAdvance l.enters) (prefixOfAdvance r.enters)
  have path := r.searchPath
  rw [← same] at path
  apply paired l.searchPath path
  cases membership i.signer f.signers
  · exact impossible l.absent
  apply paired (prefixOfAdvance l.valueTest) (prefixOfAdvance r.valueTest)
  cases value : f.value == f.ownValue
  · exact impossible l.unpaid
  exact after (eq_of_beq value)

private theorem Common.pair {g : Frame} (l : Common f i s) (r : Common g i t)
    (signers : f.signers = g.signers) (own : f.ownValue = g.ownValue)
    (amount : f.value = g.value) (ref : f.refScript = g.refScript) {expected : State}
    (after : transfer (ready i.mode s) (ready i.mode t) expected) : transfer s t expected := by
  apply Common.atValue l r signers
  intro value
  rw [← amount, ← own, value, beq_self_eq_true]
  apply paired (prefixOfAdvance l.scriptTest) (prefixOfAdvance r.scriptTest)
  rw [← ref]
  cases f.refScript == Data.Constr 1 []
  · exact impossible l.hasScript
  exact after

private theorem Progress.wrong {h : ByteString} {a : Data} (pr : Progress h a s)
    (ne : (a == script h none) = false) (expected : State) : transfer s t expected := by
  have path := pr.test
  rw [ne] at path
  exact cannotAccept (Signer.joinPrefix (prefixOfAdvance path) (prefixOfAdvance pr.miss))

private theorem different (h : ByteString) (sc : StakingCredential) :
    (script h (some sc) == script h none) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro eq
  change Data.Constr 0 [.Constr 1 [.B h], .Constr 0 [CardanoLedgerApi.IsData.Class.IsData.toData sc]] =
    Data.Constr 0 [.Constr 1 [.B h], .Constr 1 []] at eq
  cases eq

private theorem Progress.changeAddress {h : ByteString} {old : Option StakingCredential} {new : Data}
    (l : Progress h (script h old) s) (r : Progress h new t)
    (ne : old = none → (new == script h none) = false) : transfer s t .Error := by
  cases old with
  | some sc => exact l.wrong (different h sc) _
  | none =>
    apply paired (prefixOfAdvance l.test) (prefixOfAdvance r.test)
    rw [beq_self_eq_true, ne rfl]
    apply paired (prefixOfAdvance l.busy) (prefixOfAdvance r.miss)
    intro fuel _
    cases fuel <;> rfl

private theorem Finish.tail {k : ByteString} {a : Data}
    (l : Finish f k a s) (r : Finish f k a t) : transfer s t unitHalt := by
  apply paired (prefixOfAdvance l.test) (prefixOfAdvance r.test)
  cases a == key k
  · exact impossible l.miss
  apply paired (prefixOfAdvance l.output) (prefixOfAdvance r.output)
  apply paired (prefixOfAdvance (l.endState _)) (prefixOfAdvance (r.endState _))
  exact fun _ acc => Composition.accepted_runFor acc

private theorem Finish.wrong {k h : ByteString} {sc : Option StakingCredential}
    (l : Finish f k (script h sc) s) : transfer s t .Error := by
  have ne : (script h sc == key k) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro eq
    cases eq
  have path := l.test
  rw [ne] at path
  intro fuel acc
  rw [elapsed (prefixOfAdvance path) fuel] at acc
  split at acc
  · cases acc
  · exact False.elim (contradicts l.miss acc)

variable {prog : Program}

private theorem Paths.recognize (c : Paths prog) {red dat a : Data} {os : List Data} {fuel : Nat}
    (ok : runSteps default (start prog f red dat a os) fuel = unitHalt) :
    ∃ i : Input, red = i.mode.red ∧ dat = i.datum := by
  have shape : ∃ m : Mode, red = m.red := by
    apply Classical.byContradiction
    intro h
    exact contradicts (c.badAction _ _ _ _ _ h) ok
  obtain ⟨m, rfl⟩ := shape
  by_cases h : ∃ tag k q n tail, dat = Data.Constr tag (.B k :: q :: .I n :: tail)
  · obtain ⟨tag,k,q,n,tail,rfl⟩ := h
    exact ⟨⟨m,tag,k,q,n,tail⟩, rfl, rfl⟩
  · exact False.elim (contradicts (c.badDatum _ _ _ _ _ h) ok)

/-- A value mismatch reaches explicit error within 40 more steps. On the
    accepted branch the next comparison alone still requires 47 steps. -/
theorem rejectValue (c : Paths prog) (l r : Frame) (red dat a b : Data) (xs ys : List Data)
    (same : l.signers = r.signers) (own : l.ownValue = r.ownValue) (changed : l.value ≠ r.value) :
    transfer (start prog l red dat a xs) (start prog r red dat b ys) .Error := by
  intro fuel ok
  obtain ⟨i, rfl, rfl⟩ := c.recognize ok
  have left := c.common l i a xs
  have right := c.common r i b ys
  refine Common.atValue left right same ?_ fuel ok
  intro equal
  have ne : r.value ≠ r.ownValue := fun eq => changed (equal.trans (own.trans eq.symm))
  rw [beq_eq_false_iff_ne.mpr ne]
  apply Composition.cutpoint _ right.unpaid
  intro remaining small
  have early : remaining < 47 := Nat.lt_trans small (by decide)
  rw [elapsed (prefixOfAdvance left.scriptTest) remaining, if_pos early]
  intro impossible
  cases impossible

/-- For a change to the first script output's datum alone, only the progress
    path through a successful address comparison can still accept. -/
theorem afterAddress (c : Paths prog) (fr : Frame) (red dat : Data)
    (sc : Option StakingCredential) (os : List Data) (replacement : Data)
    (suffix : ∀ i : Input, i.mode = .progress → ∀ xs, i.queue = .List xs →
      let branch := fun f =>
        address (ready .progress (initial prog f i (script fr.h sc) os)) true
      transfer (branch fr) (branch {fr with outDatum := replacement}) .Error) :
    transfer (start prog fr red dat (script fr.h sc) os)
      (start prog {fr with outDatum := replacement} red dat (script fr.h sc) os) .Error := by
  intro fuel ok
  obtain ⟨i, rfl, rfl⟩ := c.recognize ok
  let changed := {fr with outDatum := replacement}
  refine Common.pair (c.common fr i (script fr.h sc) os)
    (c.common changed i (script fr.h sc) os) rfl rfl rfl rfl ?_ fuel ok
  cases mode : i.mode with
  | progress =>
    by_cases h : ∃ xs, i.queue = .List xs
    · obtain ⟨xs, eq⟩ := h
      have left := c.progress fr i (script fr.h sc) os mode xs eq
      have right := c.progress changed i (script fr.h sc) os mode xs eq
      apply paired (prefixOfAdvance left.test) (prefixOfAdvance right.test)
      change transfer (address _ (script fr.h sc == script fr.h none))
        (address _ (script fr.h sc == script fr.h none)) .Error
      cases script fr.h sc == script fr.h none
      · exact cannotAccept (prefixOfAdvance left.miss)
      · exact suffix i mode xs eq
    · exact impossible (c.badProgress _ _ _ _ mode (fun xs eq => h ⟨xs, eq⟩))
  | finish =>
    by_cases h : i.queue = .List []
    · exact (c.finish _ _ _ _ mode h).wrong
    · exact impossible (c.badFinish _ _ _ _ mode h)

/-- Both action paths certify the original guarded rule on all transaction inputs. -/
theorem certificate (c : Paths prog) : Certificate prog := by
  constructor
  · intro fr red dat k os os' fuel ok
    obtain ⟨i, rfl, rfl⟩ := c.recognize ok
    refine Common.pair (c.common fr i (key k) os) (c.common fr i (key k) os')
      rfl rfl rfl rfl ?_ fuel ok
    cases mode : i.mode with
    | progress =>
      by_cases h : ∃ xs, i.queue = .List xs
      · obtain ⟨xs, eq⟩ := h
        apply (c.progress _ _ _ _ mode xs eq).wrong
        apply beq_eq_false_iff_ne.mpr
        intro eq
        cases eq
      · exact impossible (c.badProgress _ _ _ _ mode (fun xs eq => h ⟨xs, eq⟩))
    | finish =>
      by_cases h : i.queue = .List []
      · exact Finish.tail (c.finish _ _ _ _ mode h) (c.finish _ _ _ _ mode h)
      · exact impossible (c.badFinish _ _ _ _ mode h)
  · intro fr red dat old new os ne fuel ok
    obtain ⟨i, rfl, rfl⟩ := c.recognize ok
    refine Common.pair (c.common fr i (script fr.h old) os)
      (c.common fr i new os) rfl rfl rfl rfl ?_ fuel ok
    cases mode : i.mode with
    | progress =>
      by_cases h : ∃ xs, i.queue = .List xs
      · obtain ⟨xs, eq⟩ := h
        exact Progress.changeAddress (c.progress _ _ _ _ mode xs eq) (c.progress _ _ _ _ mode xs eq) ne
      · exact impossible (c.badProgress _ _ _ _ mode (fun xs eq => h ⟨xs, eq⟩))
    | finish =>
      by_cases h : i.queue = .List []
      · exact (c.finish _ _ _ _ mode h).wrong
      · exact impossible (c.badFinish _ _ _ _ mode h)

end Formal.Universal.Properties.UP007.SignedTransition
