import BatchReplay
import Lean.Data.Json

open BatchReplay
open Formal.LinearVesting.Spec (datumData)

structure Candidate where
  inputs : Nat
  rows : List (Int × Int)
  allowed : Bool
  deriving Lean.FromJson

structure Results where
  candidates : Nat
  calls : Nat
  accepted : Nat
  totalSteps : Nat
  maxSteps : Nat
  elapsedMs : Nat
  deriving Lean.ToJson

def main : IO Unit := do
  let payload ← (← IO.getStdin).readToEnd
  let json ← IO.ofExcept (Lean.Json.parse payload)
  let cases : Array Candidate ← IO.ofExcept (Lean.fromJson? json)
  let start ← IO.monoMsNow
  let mut calls := 0
  let mut accepted := 0
  let mut maxSteps := 0
  let mut totalSteps := 0
  for c in cases do
    let base := batchContext c.inputs c.rows
    -- Keep the entire transaction fixed while each spending purpose runs.
    for input in base.scriptContextTxInfo.txInfoInputs do
      let ref := input.txInInfoOutRef
      let ctx := { base with
        scriptContextScriptInfo := .SpendingScript ref (some (datumData datum)) }
      let label := s!"k={c.inputs} rows={c.rows} ref={ref.txOutRefIdx}"
      let (_, actual, steps) ← compareClaim label datum ctx c.allowed
      calls := calls + 1
      if actual then accepted := accepted + 1
      totalSteps := totalSteps + steps
      maxSteps := max maxSteps steps
  let elapsed := (← IO.monoMsNow) - start
  let result : Results := ⟨cases.size, calls, accepted, totalSteps, maxSteps, elapsed⟩
  IO.println (Lean.toJson result).compress
