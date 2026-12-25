import Formal.Universal.TxModels.Definitions.TxM016

namespace Formal.Universal.TxModels.TxM023

open CardanoLedgerApi.V3 (ScriptContext)
open CardanoLedgerApi.V1.Time (POSIXTimeRange lowerBound strictUpperBound)
open CardanoLedgerApi.IsData.Class (IsData)
open PlutusCore.ByteString (ByteString)

structure Leaves where
  base : TxM016.Leaves
  /-- None preserves TxM-016. Some n gives an exclusive end n + 1 ms after the start. -/
  extra : Option Nat := none

def endAt (start : Int) (n : Nat) : Int := start + n + 1

def window (start stop : Int) : POSIXTimeRange := ⟨lowerBound start, strictUpperBound stop⟩

def setWindow (c : ScriptContext) (start stop : Int) : ScriptContext :=
  { c with scriptContextTxInfo := { c.scriptContextTxInfo with
      txInfoValidRange := IsData.toData (window start stop) } }

def spend (hash : ByteString) (p : Leaves) : ScriptContext :=
  let c := TxM016.spend hash p.base
  match p.extra with
  | none => c
  | some n => setWindow c p.base.validFrom (endAt p.base.validFrom n)

/-- Every original leaf produces exactly the same context. -/
theorem embed (hash : ByteString) (p : TxM016.Leaves) :
    spend hash ⟨p, none⟩ = TxM016.spend hash p := rfl

def metadata : Metadata := {
  id := "TxM-023"
  title := "Hash-bound spending with an optional validity end"
  plutus_version := "v3"
  description := "Every TxM-016 input keeps its inclusive start. The upper bound can remain unbounded " ++
    "or end at a later, exclusive time. The program hash, values, inputs and outputs use the same " ++
    "construction. The property still checks context validity." }

def runnable : Runnable := {
  metadata, context := ``spend, admission := .unparameterizedSpendingV3, bindTargetHash := true }

end Formal.Universal.TxModels.TxM023
