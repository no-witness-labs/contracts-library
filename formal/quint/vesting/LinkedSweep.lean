import BatchReplay
import Lean.Data.Json

open BatchReplay
open CardanoLedgerApi.V3
open Formal.LinearVesting.Spec (VestingDatum datumData)
open Formal.LinearVesting.TxBuilder (spendCtx)
open Formal.LinearVesting.Tests (ben pol emptyInfo fromT)

namespace Linked

structure Proposal where
  tick : Nat
  rows : List (Int × Int)
  allowed : Bool
  deriving Lean.FromJson

structure Chain where
  firstTick : Nat
  first : List (Int × Int)
  proposals : Array Proposal
  deriving Lean.FromJson

structure Stats where
  calls : Nat := 0
  accepted : Nat := 0
  maxSteps : Nat := 0
  deriving Lean.ToJson

def terms : VestingDatum :=
  { datum with vesting := [⟨pol, "a", 3⟩, ⟨pol, "b", 2⟩] }

-- Output position is significant even when two balances are equal.
def spendAll (producer : TxInfo) : List TxInInfo :=
  producer.txInfoOutputs.zipIdx.map fun (out, i) =>
    ⟨⟨producer.txInfoId, Int.ofNat i⟩, out⟩

def linked (producer consumer : TxInfo) : Bool :=
  producer.txInfoId != consumer.txInfoId &&
  producer.txInfoOutputs.length == consumer.txInfoInputs.length &&
  consumer.txInfoInputs.zipIdx.all fun (input, i) =>
    input.txInInfoOutRef.txOutRefId == producer.txInfoId &&
    input.txInInfoOutRef.txOutRefIdx == Int.ofNat i &&
    producer.txInfoOutputs[i]? == some input.txInInfoResolved

def checkBatch (producer : TxInfo) (id : TxId) (p : Proposal) (stats : Stats) :
    IO (TxInfo × Stats) := do
  let inputs := spendAll producer
  let first :: _ := inputs | throw (IO.userError "no live continuation")
  let ctx := spendCtx { emptyInfo with txInfoId := id } inputs (outputsFor terms p.rows)
    [] (fromT (1000 + 250 * Int.ofNat p.tick)) [ben] .claim first.txInInfoOutRef terms
  let info := ctx.scriptContextTxInfo
  unless linked producer info do throw (IO.userError "broken continuation link")
  let mut result := stats
  for input in info.txInfoInputs do
    let ref := input.txInInfoOutRef
    let current := { ctx with scriptContextScriptInfo := .SpendingScript ref (some (datumData terms)) }
    let name := s!"producer={producer.txInfoId} ref={ref.txOutRefIdx} tick={p.tick} rows={p.rows}"
    let (_, accepted, steps) ← compareClaim name terms current p.allowed
    result := { calls := result.calls + 1
                accepted := result.accepted + (if accepted then 1 else 0)
                maxSteps := max result.maxSteps steps }
  return (info, result)

def lock : TxInfo :=
  { emptyInfo with txInfoId := "00", txInfoOutputs := outputsFor terms [(3,2), (3,2)] }

-- Equal balances still require distinct references to the correct producer.
private def linkedExample : TxInfo :=
  { emptyInfo with txInfoId := "01", txInfoInputs := spendAll lock }

#guard linked lock linkedExample
#guard !linked { lock with txInfoId := "ff" } linkedExample
#guard !linked { lock with txInfoOutputs := outputsFor terms [(3,2), (2,2)] } linkedExample
#guard !linked lock { linkedExample with
  txInfoInputs := (spendAll lock).take 1 ++ (spendAll lock).take 1 }

end Linked

open Linked

def main : IO Unit := do
  let payload ← (← IO.getStdin).readToEnd
  let json ← IO.ofExcept (Lean.Json.parse payload)
  let groups : Array Chain ← IO.ofExcept (Lean.fromJson? json)
  let start ← IO.monoMsNow
  let mut initial : Stats := {}
  let mut next : Stats := {}
  for group in groups do
    let (producer, checked) ←
      if group.firstTick == 0 then do
        unless group.first == [(3,2), (3,2)] do throw (IO.userError "unexpected initial lock")
        pure (lock, initial)
      else
        checkBatch lock "01" ⟨group.firstTick, group.first, true⟩ initial
    initial := checked
    -- Siblings are independent alternatives from the same accepted outputs.
    for proposal in group.proposals do
      if proposal.tick < group.firstTick then throw (IO.userError "time moved backwards")
      let (_, updated) ← checkBatch producer "02" proposal next
      next := updated
  let elapsed := (← IO.monoMsNow) - start
  let report := Lean.Json.mkObj [
    ("initial", Lean.toJson initial), ("follow", Lean.toJson next),
    ("elapsedMs", Lean.toJson elapsed)]
  IO.println report.compress
