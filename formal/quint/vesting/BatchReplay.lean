import Formal.LinearVesting.Tests

open CardanoLedgerApi.V3
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.Data (Data)
open PlutusCore.UPLC.CekMachine
open PlutusCore.UPLC.Term (Program)
open Formal.LinearVesting.Spec
open Formal.LinearVesting.Script (spendValidator)
open Formal.LinearVesting.TxBuilder
open Formal.LinearVesting.Tests (sh ben lk ref0 pol emptyInfo fromT)

namespace BatchReplay

-- Distinguish an actual CEK error from the local execution cutoff.
def evaluate (ctx : ScriptContext) (limit : Nat := 5000000) : IO (Bool × Nat) := do
  let .Program _ body := spendValidator
  let mut state := initialState (applyParams body [toTerm ctx])
  for i in [:limit] do
    match state with
    | .Halt (.VCon .Unit) => return (true, i)
    | .Error => return (false, i)
    | .Halt _ => throw (IO.userError "unexpected return value")
    | _ => state := step default state
  throw (IO.userError "step limit reached")

def datum : VestingDatum :=
  ⟨.PubKeyCredential ben, .PubKeyCredential lk,
    [⟨pol, "a", 3⟩, ⟨pol, "b", 1⟩], 1000, 2000, 3000⟩

def value (a b : Int) (lovelace : Int := 2000000) : List (Data × Data) :=
  let tokens := [(Data.B "a", Data.I a), (Data.B "b", Data.I b)].filter
    (fun pair => pair.2 != Data.I 0)
  [(Data.B "", Data.Map [(Data.B "", Data.I lovelace)])] ++
    (if tokens.isEmpty then [] else [(Data.B pol, Data.Map tokens)])

def compareClaim (name : String) (d : VestingDatum) (ctx : ScriptContext)
    (expected : Bool) : IO (Bool × Bool × Nat) := do
  let model := specAccepts d .claim ctx
  let (accepted, steps) ← evaluate ctx
  unless model == expected && accepted == expected do
    throw (IO.userError s!"unexpected result for {name}: expected={expected} spec={model} validator={accepted}")
  return (model, accepted, steps)

def checkClaim (name : String) (d : VestingDatum) (ctx : ScriptContext)
    (expected : Bool) : IO Unit := do
  let (model, accepted, steps) ← compareClaim name d ctx expected
  IO.println s!"{name}: expected={expected}, spec={model}, validator={accepted}, steps={steps}"

def outputsFor (d : VestingDatum) (rows : List (Int × Int)) : List TxOut :=
  rows.map fun (a, b) =>
    ⟨⟨.ScriptCredential sh, none⟩, value a b, .OutputDatum (datumData d), none⟩

def batchContext (k : Nat) (rows : List (Int × Int)) : ScriptContext :=
  let inputs := (List.range k).map fun i =>
    ownInput ⟨ref0.txOutRefId, Int.ofNat i⟩ sh (value 3 1) datum
  let outputs := outputsFor datum rows
  spendCtx emptyInfo inputs outputs [] (fromT 1500) [ben] .claim ref0 datum

def replay (name : String) (k : Nat) (rows : List (Int × Int)) (expected : Bool) : IO Unit :=
  checkClaim name datum (batchContext k rows) expected

def claimStep (name : String) (tick previous remaining : Int) (expected : Bool) : IO Unit := do
  let d := Formal.LinearVesting.Tests.dOdd
  let input := ownInput ref0 sh (Formal.LinearVesting.Tests.val 2000000 previous) d
  let outputs := if remaining == 0 then []
    else [(Formal.LinearVesting.Tests.cont d remaining).toTxOut]
  let ctx := spendCtx emptyInfo [input] outputs [] (fromT (1000 + 250 * tick))
    [ben] .claim ref0 d
  checkClaim name d ctx expected

-- Alternative spends of the same five-token continuation after a partial claim.
-- One simulator tick corresponds to 1000 milliseconds.
private def recoveryTerms : VestingDatum :=
  { Formal.LinearVesting.Tests.dOdd with startTime := 1000, endTime := 5000, recoveryTime := 7000 }

def checkClosure (r : VestingRedeemer) (lower : Int) (inclusive : Bool)
    (expected : Bool) : IO Unit := do
  let who := match r with | .claim => ben | .cancel => lk
  let addr : Address := ⟨.ScriptCredential sh, some (.StakingHash (.PubKeyCredential lk))⟩
  let utxo : TxInInfo := ⟨⟨"02", 0⟩, ⟨addr, Formal.LinearVesting.Tests.val 2000000 5,
    .OutputDatum (datumData recoveryTerms), none⟩⟩
  let paid := KeyOut.toTxOut ⟨who, Formal.LinearVesting.Tests.val 2000000 5⟩
  let interval : POSIXTimeRange :=
    ⟨.FiniteLowerBound lower inclusive, .InfiniteUpperBound .PosInf⟩
  let ctx := spendCtx emptyInfo [utxo] [paid] [] interval [who] r utxo.txInInfoOutRef recoveryTerms
  let model := specAccepts recoveryTerms r ctx
  let (ok, steps) ← evaluate ctx
  let action := match r with | .claim => "Claim" | .cancel => "Cancel"
  IO.println s!"{action} lower={lower} inclusive={inclusive}: spec={model} compiled={ok} steps={steps}"
  unless model == expected && ok == expected do
    throw (IO.userError s!"unexpected result for {action} at {lower}")

#eval replay "exact" 3 [(2,1), (2,1), (2,1)] true
#eval replay "extra" 3 [(2,1), (2,1), (2,1), (2,1)] true
#eval replay "countAlone" 3 [(2,1), (1,1), (2,2), (0,0)] false
#eval replay "fundingAlone" 2 [(2,1)] false
#eval replay "aggregateAlone" 1 [(1,0), (0,1), (2,0), (0,1)] false

end BatchReplay
