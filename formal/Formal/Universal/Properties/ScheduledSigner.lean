import Formal.Universal.Properties.SignerLoop

/-! A sufficient output-independence proof for an instalment schedule.
The action and malformed data checks rule out every early error path.
The three integer tests and the variable-length signer search then give
equal-cost executions for arbitrary output lists. Each transition must
be verified on the supplied program. -/

set_option autoImplicit false

namespace Formal.Universal.Properties.ScheduledSigner

open UP013.VestingRange
open Composition (Prefix unitHalt)
open Signer (advance result prefixOfAdvance joinPrefix membership cost)
open SignerLoop (init atLoop elapsed noUnit argument outcome Steps loop)
open Support (runFor acceptance_excludes_rejection)
open Support.Continuations (withOutputs redirectContinuations ownInput?)
open TxModels.TxM016 (Leaves spend)
open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (State runSteps cekExecuteProgram)
open CardanoLedgerApi.IsData.Class (toTerm)
open CardanoLedgerApi.V3 (TxOut)

private def initial (prog : Program) (hash : ByteString) (p : Leaves) (d : Data)
    (outs : List TxOut) :=
  init prog (withOutputs (spend hash {p with redeemer := .Constr 0 [], datum := d}) outs)

private def first (prog : Program) (hash : ByteString) (p : Leaves) (d : Data) :=
  initial prog hash p d (spend hash p).scriptContextTxInfo.txInfoOutputs

private def answer (s : State) (n : Nat) (b : Bool) :=
  result (SearchBridge.continuation (atLoop n s)) b

private def afterPeriod (s : State) := answer s 424 true
private def afterNumber (s : State) := answer (afterPeriod s) 56 true
private def afterTime (s : State) := answer (afterNumber s) 137 true
private def entry (s : State) := atLoop 100 (afterTime s)

private structure Gate (s : State) (n : Nat) (b : Bool) : Prop where
  test : advance n s = some (answer s n b)
  no : runFor (answer s n false) 25 = some .Error

private structure Search (s : State) (key : ByteString) (signers : List ByteString) : Prop where
  enter : advance 100 (afterTime s) = some (entry s)
  actual : argument (entry s) signers = entry s
  scan : Steps (entry s) key
  exit : ∀ b : Bool, advance 13 (outcome (entry s) b) = some (if b then unitHalt else .Error)

/-- The datum tag and trailing data are unrestricted. Each gate equation
    must hold before and after an arbitrary output replacement. -/
structure Certificate (prog : Program) : Prop where
  action : ∀ (hash : ByteString) (p : Leaves) (r : Data), r ≠ .Constr 0 [] →
    runFor (init prog (spend hash {p with redeemer := r})) 227 = some .Error
  badPeriod : ∀ hash p d, (¬ ∃ t a b n rest, d = Data.Constr t (a :: b :: .I n :: rest)) →
    runFor (first prog hash p d) 423 = some .Error
  period : ∀ hash p t a b n rest outs,
    Gate (initial prog hash p (.Constr t (a :: b :: .I n :: rest)) outs) 424 (decide (0 < n))
  badNumber : ∀ hash p t a b n rest, (¬ ∃ k xs, rest = Data.I k :: xs) →
    runFor (afterPeriod (first prog hash p (.Constr t (a :: b :: .I n :: rest)))) 55 = some .Error
  number : ∀ hash p t a b n k xs outs,
    Gate (afterPeriod (initial prog hash p (.Constr t (a :: b :: .I n :: .I k :: xs)) outs)) 56 (decide (0 < k))
  badStart : ∀ hash p t a b n k xs, (∀ z, b ≠ Data.I z) →
    runFor (afterNumber (first prog hash p (.Constr t (a :: b :: .I n :: .I k :: xs)))) 43 = some .Error
  due : ∀ hash p t a z n k xs outs,
    Gate (afterNumber (initial prog hash p (.Constr t (a :: .I z :: .I n :: .I k :: xs)) outs)) 137
      (decide (z + n * k ≤ p.validFrom))
  badKey : ∀ hash p t a z n k xs, (∀ key, a ≠ Data.B key) →
    runFor (afterTime (first prog hash p (.Constr t (a :: .I z :: .I n :: .I k :: xs)))) 31 = some .Error
  search : ∀ hash p t key z n k xs outs,
    Search (initial prog hash p (.Constr t (.B key :: .I z :: .I n :: .I k :: xs)) outs)
      key p.signers

private theorem pass {s : State} {n fuel : Nat} {b : Bool} (gate : Gate s n b)
    (ok : runSteps default s fuel = unitHalt) :
    b = true ∧ runSteps default (answer s n true) (fuel - n) = unitHalt := by
  rw [elapsed (prefixOfAdvance gate.test) fuel] at ok
  split at ok
  · cases ok
  · cases b
    · exact False.elim (noUnit gate.no ok)
    · exact ⟨rfl, ok⟩

private theorem recognized {prog : Program} (h : Certificate prog) (hash : ByteString) (p : Leaves) (fuel : Nat)
    (ok : cekExecuteProgram prog [toTerm (spend hash p)] fuel = unitHalt) :
    ∃ (tag : Int) (key : ByteString) (start period number : Int) (tail : List Data),
      p.redeemer = .Constr 0 [] ∧
      p.datum = .Constr tag (.B key :: .I start :: .I period :: .I number :: tail) ∧
      decide (0 < period) = true ∧ decide (0 < number) = true ∧
      decide (start + period * number ≤ p.validFrom) = true := by
  have run : runSteps default (init prog (spend hash p)) fuel = unitHalt := by cases prog; exact ok
  have r : p.redeemer = .Constr 0 [] := by
    apply Classical.byContradiction; intro bad
    exact noUnit (h.action hash p p.redeemer bad) run
  have start : runSteps default (first prog hash p p.datum) fuel = unitHalt := by
    unfold first initial
    rw [← r]
    exact run
  have fields : ∃ t a b n rest, p.datum = Data.Constr t (a :: b :: .I n :: rest) := by
    apply Classical.byContradiction; intro bad
    exact noUnit (h.badPeriod hash p p.datum bad) start
  obtain ⟨t, a, b, n, rest, orig⟩ := fields
  rw [orig] at start
  let outs := (spend hash p).scriptContextTxInfo.txInfoOutputs
  obtain ⟨pn, s1⟩ := pass (h.period hash p t a b n rest outs) start
  have containsNumber : ∃ k xs, rest = Data.I k :: xs := by
    apply Classical.byContradiction; intro bad
    exact noUnit (h.badNumber hash p t a b n rest bad) s1
  obtain ⟨k, xs, rfl⟩ := containsNumber
  obtain ⟨pk, s2⟩ := pass (h.number hash p t a b n k xs outs) s1
  have containsStart : ∃ z, b = Data.I z := by
    apply Classical.byContradiction; intro bad
    exact noUnit (h.badStart hash p t a b n k xs (fun z eq => bad ⟨z, eq⟩)) s2
  obtain ⟨z, rfl⟩ := containsStart
  obtain ⟨due, s3⟩ := pass (h.due hash p t a z n k xs outs) s2
  have containsKey : ∃ key, a = Data.B key := by
    apply Classical.byContradiction; intro bad
    exact noUnit (h.badKey hash p t a z n k xs (fun key eq => bad ⟨key, eq⟩)) s3
  obtain ⟨key, rfl⟩ := containsKey
  exact ⟨t, key, z, n, k, xs, r, orig, pn, pk, due⟩

private theorem reaches {prog : Program} (h : Certificate prog) (hash : ByteString) (p : Leaves)
    (t : Int) (key : ByteString) (z n k : Int) (xs : List Data) (outs : List TxOut)
    (hp : decide (0 < n) = true) (hn : decide (0 < k) = true)
    (ht : decide (z + n * k ≤ p.validFrom) = true) :
    Prefix (717 + cost key p.signers + 13)
      (initial prog hash p (.Constr t (.B key :: .I z :: .I n :: .I k :: xs)) outs)
      (if membership key p.signers then unitHalt else .Error) := by
  have period := (h.period hash p t (.B key) (.I z) n (.I k :: xs) outs).test
  have number := (h.number hash p t (.B key) (.I z) n k xs outs).test
  have due := (h.due hash p t (.B key) z n k xs outs).test
  rw [hp] at period
  rw [hn] at number
  rw [ht] at due
  have path := h.search hash p t key z n k xs outs
  have find := loop path.scan p.signers
  rw [path.actual] at find
  have before := joinPrefix (joinPrefix (joinPrefix (prefixOfAdvance period)
    (prefixOfAdvance number)) (prefixOfAdvance due)) (prefixOfAdvance path.enter)
  exact joinPrefix (joinPrefix before find) (prefixOfAdvance (path.exit _))

private theorem preserves {prog : Program} (h : Certificate prog) (hash : ByteString)
    (fuel : Nat) (p : Leaves) (outs : List TxOut)
    (ok : cekExecuteProgram prog [toTerm (spend hash p)] fuel = unitHalt) :
    cekExecuteProgram prog [toTerm (withOutputs (spend hash p) outs)] fuel = unitHalt := by
  obtain ⟨t, key, z, n, k, xs, red, dat, hp, hn, ht⟩ := recognized h hash p fuel ok
  have unchanged : {p with
      datum := .Constr t (.B key :: .I z :: .I n :: .I k :: xs)
      redeemer := .Constr 0 []} = p := by rw [← red, ← dat]
  have same := SignerLoop.equal
    (reaches h hash p t key z n k xs outs hp hn ht)
    (reaches h hash p t key z n k xs (spend hash p).scriptContextTxInfo.txInfoOutputs hp hn ht) fuel
  unfold initial at same
  rw [unchanged] at same
  cases prog
  exact same.trans ok

theorem unreachable {prog : Program} (h : Certificate prog) (hash : ByteString) (fuel : Nat) :
    TxModels.ContinuationGuards.Unreachable prog fuel (spend hash) := by
  intro p ok
  apply acceptance_excludes_rejection
  unfold redirectContinuations
  cases ownInput? (spend hash p) with
  | none => exact ok
  | some _ => exact preserves h hash fuel p _ ok

/-- A single sample can rule out an irrelevant proof attempt. Only the
    complete symbolic certificate below can discharge the guard. -/
def detects (prog : Program) : Bool :=
  let seed := TxModels.TxM016.candidates[0]'(by decide)
  SignerLoop.search 718 0 (SignerLoop.start prog "sample" "key"
    {seed with validFrom := 2} 0 [.I 1, .I 1, .I 1] []) == some 717

open Lean Elab Tactic Meta in
elab "proveScheduledSignerExclusion " prog:term : tactic => do
  let probe ← elabTerm (← `(term| detects $prog)) none
  unless (← whnf probe).isConstOf ``Bool.true do
    throwError "No scheduled signer search detected"
  evalTactic (← `(tactic|
    (apply unreachable (prog := $prog)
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
       | Constr t fields =>
         cases fields with
         | nil => rfl
         | cons a l =>
           cases l with
           | nil => rfl
           | cons b l =>
             cases l with
             | nil => rfl
             | cons c rest =>
               cases c with
               | I n => exact False.elim (bad ⟨t, a, b, n, rest, rfl⟩)
               | Map _ | List _ | Constr _ _ | B _ => rfl
       | Map _ | List _ | I _ | B _ => rfl
     · intros; constructor <;> rfl
     · intro hash p t a b n rest bad
       cases rest with
       | nil => rfl
       | cons num xs =>
         cases num with
         | I k => exact False.elim (bad ⟨k, xs, rfl⟩)
         | Map _ | List _ | Constr _ _ | B _ => rfl
     · intros; constructor <;> rfl
     · intro hash p t a b n k xs bad
       cases b with
       | I z => exact False.elim (bad z rfl)
       | Map _ | List _ | Constr _ _ | B _ => rfl
     · intros; constructor <;> rfl
     · intro hash p t a z n k xs bad
       cases a with
       | B key => exact False.elim (bad key rfl)
       | Map _ | List _ | Constr _ _ | I _ => rfl
     · intros
       constructor
       · rfl
       · rfl
       · exact ⟨rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩
       · intro b; cases b <;> rfl)))

end Formal.Universal.Properties.ScheduledSigner
