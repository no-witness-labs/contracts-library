import Formal.LinearVesting.Robustness
import Formal.LinearVesting.Tests

/-!
Cumulative release for one group of identical vesting schedules.
The group spends every continuation together. A link compares resolved
outputs up to permutation, preserving duplicate occurrences.
-/

namespace VestingInduction

open CardanoLedgerApi.V1.Value (valueOf)
open CardanoLedgerApi.V3
open Formal.LinearVesting.Spec
open Formal.LinearVesting.Robustness

def balance (a : VestedAsset) (rows : List TxOut) : Int :=
  (rows.map fun o => valueOf a.policy a.name o.txOutValue).sum

def matchingInputs (d : VestingDatum) (own : TxOut) (ctx : ScriptContext) : List TxOut :=
  (ctx.scriptContextTxInfo.txInfoInputs.filter fun i =>
    isContinuation d own i.txInInfoResolved).map (·.txInInfoResolved)

/-- A funded lock followed by any finite number of whole-group claims.
The schedule, no-top-up rule, monotone times and closure match induction.qnt. -/
inductive Reachable (d : VestingDatum) (m : Nat) : Int → List TxOut → Prop where
  | lock (rows : List TxOut) (positive : 0 < m) (count : rows.length = m)
      (funded : ∀ o ∈ rows, ∀ a ∈ d.vesting, valueOf a.policy a.name o.txOutValue = a.total) :
      Reachable d m d.startTime rows
  | claim {previous : Int} {prior : List TxOut} (history : Reachable d m previous prior)
      (ctx : ScriptContext) (own : TxOut) (now : Int)
      (accepted : specAccepts d .claim ctx = true)
      (resolved : ownInputOf ctx = some own) (time : claimTimeOf ctx = some now)
      (linked : (matchingInputs d own ctx).Perm prior)
      (ordered : previous ≤ now) (bounded : now ≤ d.endTime)
      (noTopUp : ∀ a ∈ d.vesting,
        balance a (continuations d own ctx.scriptContextTxInfo) ≤ balance a prior)
      (close : now = d.endTime → continuations d own ctx.scriptContextTxInfo = []) :
      Reachable d m now (continuations d own ctx.scriptContextTxInfo)

private theorem fundedBalance (a : VestedAsset) (rows : List TxOut)
    (h : ∀ o ∈ rows, valueOf a.policy a.name o.txOutValue = a.total) :
    balance a rows = rows.length * a.total := by
  induction rows with
  | nil => simp [balance]
  | cons o rows ih =>
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold balance at tail ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ,
      Int.add_mul, Int.one_mul, tail, h o (by simp)]
    omega

private theorem sumRemainders (a : VestedAsset) (rows : List TxOut) (r : Int)
    (h : ∀ o ∈ rows, r ≤ valueOf a.policy a.name o.txOutValue) :
    (rows.length : Int) * r ≤ balance a rows := by
  induction rows with
  | nil => simp [balance]
  | cons o rows ih =>
    have head := h o (by simp)
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold balance at tail ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ,
      Int.add_mul, Int.one_mul]
    omega

variable {d : VestingDatum} {m : Nat} {t : Int} {rows : List TxOut} {a : VestedAsset}

/-- Preserve the original count until expiry and sum the per-output C4 bound. -/
theorem batchInvariant (history : Reachable d m t rows)
    (ha : a ∈ d.vesting) (hs : d.startTime < d.endTime) :
    d.startTime ≤ t ∧ t ≤ d.endTime ∧
    balance a rows ≤ m * a.total ∧ (t = d.endTime → rows = []) ∧
    (t < d.endTime → m ≤ rows.length ∧
      (rows.length : Int) * required a.total d.startTime d.endTime t ≤ balance a rows) := by
  induction history with
  | lock rows _ count funded =>
    rw [fundedBalance a rows (fun o ho => funded o ho a ha), count]
    simp [required, vested, Int.le_of_lt hs, Int.ne_of_lt hs]
  | @claim previous prior _ ctx own now accepted resolved time linked ordered bounded noTopUp close ih =>
    obtain ⟨hstart, _, hmax, _, hcount⟩ := ih
    refine ⟨Int.le_trans hstart ordered, bounded, Int.le_trans (noTopUp a ha) hmax, close, ?_⟩
    intro before
    have count := claim_requires_continuation_per_input accepted resolved time before
    have eq : sharedInputCount d own ctx.scriptContextTxInfo = prior.length := by
      simpa only [matchingInputs, List.length_map, sharedInputCount] using linked.length_eq
    rw [eq] at count
    have priorCount := (hcount (Int.lt_of_le_of_lt ordered before)).1
    refine ⟨Nat.le_trans priorCount count, ?_⟩
    exact sumRemainders a _ _ (fun o ho =>
      claim_requires_remainder accepted resolved time before o ho a ha)

/-- The M1.2 vesting function uses floor division on the closed interval. -/
private theorem vested_eq_floor (hs : d.startTime < d.endTime)
    (lo : d.startTime ≤ t) (hi : t ≤ d.endTime) (total : Int) :
    vested total d.startTime d.endTime t =
      total * (t - d.startTime) / (d.endTime - d.startTime) := by
  unfold vested
  split
  · rename_i before
    have : t = d.startTime := Int.le_antisymm before lo
    simp [this]
  · split
    · have : t = d.endTime := by omega
      rw [this, Int.mul_ediv_cancel total (Int.ne_of_gt (Int.sub_pos.mpr hs))]
    · rfl

/-- Every reachable prefix respects the original per-instance floor, even
after splitting a batch into more continuations. -/
theorem cumulativeI2 (history : Reachable d m t rows)
    (ha : a ∈ d.vesting) (htotal : 0 ≤ a.total) (hs : d.startTime < d.endTime) :
    let paid := m * a.total - balance a rows
    let duration := d.endTime - d.startTime
    let elapsed := t - d.startTime
    0 ≤ paid ∧ paid ≤ m * (a.total * elapsed / duration) ∧
      paid * duration ≤ m * a.total * elapsed := by
  obtain ⟨lo, hi, hmax, close, partialBound⟩ := batchInvariant history ha hs
  have hd : 0 < d.endTime - d.startTime := Int.sub_pos.mpr hs
  have hfloor : a.total * (t - d.startTime) / (d.endTime - d.startTime) ≤ a.total :=
    Int.ediv_le_of_le_mul hd (Int.mul_le_mul_of_nonneg_left (Int.sub_le_sub_right hi d.startTime) htotal)
  have bound : m * a.total - balance a rows ≤
      m * (a.total * (t - d.startTime) / (d.endTime - d.startTime)) := by
    by_cases early : t < d.endTime
    · obtain ⟨hcount, hrest⟩ := partialBound early
      unfold required at hrest
      rw [vested_eq_floor hs lo hi] at hrest
      have lower := Int.le_trans (Int.mul_le_mul_of_nonneg_right
        (Int.ofNat_le.mpr hcount) (Int.sub_nonneg_of_le hfloor)) hrest
      rw [Int.mul_sub] at lower
      omega
    · have he : t = d.endTime := by omega
      rw [close he, he, Int.mul_ediv_cancel a.total (Int.ne_of_gt hd)]
      simp [balance]
  refine ⟨Int.sub_nonneg_of_le hmax, bound, ?_⟩
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_right bound (Int.le_of_lt hd)) ?_
  rw [Int.mul_assoc, Int.mul_assoc (m : Int) a.total]
  exact Int.mul_le_mul_of_nonneg_left (Int.ediv_mul_le _ (Int.ne_of_gt hd)) (Int.natCast_nonneg m)

#print axioms cumulativeI2

end VestingInduction

/-! A concrete check of the history premises. Two locks split into three
continuations at halfway, then each releases one more unit at three quarters.
The last two controls try to merge outputs and to release too early. -/
namespace VestingInduction.Example

open CardanoLedgerApi.V3
open Formal.LinearVesting.Spec
open Formal.LinearVesting.Robustness
open Formal.LinearVesting.TxBuilder
open Formal.LinearVesting.Tests (dKey ben emptyInfo ref0 fromT cont)

private def terms : VestingDatum :=
  { dKey with vesting := dKey.vesting.map fun a => { a with total := 3 } }

private def row (qty : Int) : TxOut := (cont terms qty).toTxOut

private def spend (n : Nat) (previous now : Int) (outputs : List TxOut) : ScriptContext :=
  let inputs := (List.range n).map fun i =>
    (⟨⟨ref0.txOutRefId, Int.ofNat i⟩, row previous⟩ : TxInInfo)
  spendCtx emptyInfo inputs outputs [] (fromT now) [ben] .claim ref0 terms

private def checkStep (n : Nat) (previous now : Int) (outputs : List TxOut) : Bool :=
  let ctx := spend n previous now outputs
  let inputs := List.replicate n (row previous)
  let own := row previous
  specAccepts terms .claim ctx &&
    ownInputOf ctx == some own && claimTimeOf ctx == some now &&
    matchingInputs terms own ctx == inputs &&
    continuations terms own ctx.scriptContextTxInfo == outputs &&
    terms.vesting.all (fun a => balance a outputs <= balance a inputs)

#guard terms.vesting.all (fun a => balance a [row 3, row 3] == 2 * a.total)
#guard checkStep 2 3 1500 [row 2, row 2, row 2]
#guard checkStep 3 2 1750 [row 1, row 1, row 1]
#guard checkStep 3 1 2000 []
#guard !checkStep 3 2 1750 [row 2, row 1]
#guard !checkStep 3 2 1500 [row 1, row 1, row 1]
end VestingInduction.Example
