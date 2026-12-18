import BatchReplay
import Lean.Data.Json

open CardanoLedgerApi.V3
open Formal.LinearVesting.Spec
open Formal.LinearVesting.TxBuilder (spendCtx)
open Formal.LinearVesting.Tests (sh ben lk pol emptyInfo fromT)

namespace LedgerReplay

structure Terms where
  totalA : Nat
  totalB : Nat
  start : Nat
  finish : Nat
  recovery : Nat
  deriving Lean.FromJson

structure Output where
  owner : String
  stake : String
  ada : Nat
  a : Nat
  b : Nat
  terms : Option Terms
  deriving Lean.FromJson

structure Input where
  producer : Nat
  index : Nat
  resolved : Output
  deriving Lean.FromJson

structure Spend where
  name : String
  txId : Nat
  inputs : List Input
  outputs : List Output
  fee : Nat
  lower : Nat
  signer : String
  action : String
  expected : Bool
  deriving Lean.FromJson

def Terms.datum (t : Terms) : VestingDatum :=
  ⟨.PubKeyCredential ben, .PubKeyCredential lk,
   [⟨pol, "a", t.totalA⟩, ⟨pol, "b", t.totalB⟩],
   1000 * t.start, 1000 * t.finish, 1000 * t.recovery⟩

-- Numeric ordering of the fixture's references must survive translation to bytes.
def identifier (id : Nat) : TxId :=
  ⟨if id < 10 then "0" ++ toString id else toString id⟩

def key : String → Except String PubKeyHash
  | "Alice" => .ok lk
  | "Bob" => .ok ben
  | _ => .error "unknown wallet"

def Output.convert (o : Output) : Except String TxOut := do
  let v := BatchReplay.value o.a o.b (1000000 * o.ada)
  match o.owner, o.stake, o.terms with
  | "vesting", pool, some terms =>
    let stake : PubKeyHash ← match pool with
      | "PoolA" => pure "a1"
      | "PoolB" => pure "b1"
      | _ => throw "unknown stake credential"
    let addr : Address := ⟨.ScriptCredential sh, some (.StakingHash (.PubKeyCredential stake))⟩
    return ⟨addr, v, .OutputDatum (datumData terms.datum), none⟩
  | owner, "", none => return ⟨⟨.PubKeyCredential (← key owner), none⟩, v, .NoOutputDatum, none⟩
  | _, _, _ => throw "unexpected address or datum"

def Input.outRef (i : Input) : TxOutRef := ⟨identifier i.producer, i.index⟩

structure Stats where
  transactions : Nat := 0
  calls : Nat := 0
  accepted : Nat := 0
  cancels : Nat := 0
  maxSteps : Nat := 0
  deriving Lean.ToJson

def check (tx : Spend) (stats : Stats) (limit : Nat) : IO Stats := do
  let r : VestingRedeemer ← match tx.action with
    | "Claim" => pure .claim
    | "Cancel" => pure .cancel
    | _ => throw (IO.userError "unexpected action")
  let signer ← IO.ofExcept (key tx.signer)
  let inputs : List TxInInfo ← tx.inputs.mapM fun i => do
    return ⟨i.outRef, ← IO.ofExcept i.resolved.convert⟩
  let outputs ← tx.outputs.mapM fun o => IO.ofExcept o.convert
  let scripts := tx.inputs.filter fun i => i.resolved.owner == "vesting"
  if scripts.isEmpty then throw (IO.userError s!"{tx.name}: missing script input")
  let info := { emptyInfo with
    txInfoId := identifier tx.txId
    txInfoFee := 1000000 * tx.fee
    txInfoRedeemers := scripts.map fun i => (.Spending i.outRef, redeemerData r) }
  let mut result := { stats with transactions := stats.transactions + 1 }
  for i in scripts do
    let label := s!"{tx.name} input={i.producer}#{i.index}"
    let some terms := i.resolved.terms | throw (IO.userError s!"{label}: missing terms")
    let d := terms.datum
    let ctx := spendCtx info inputs outputs [] (fromT (1000 * tx.lower)) [signer] r i.outRef d
    unless CardanoLedgerApi.V3.Contexts.validScriptContext ctx do
      throw (IO.userError s!"{label}: invalid V3 context")
    let spec := specAccepts d r ctx
    let (accepted, steps) ← try BatchReplay.evaluate ctx limit
      catch e => throw (IO.userError s!"{label}: {e}")
    unless spec == tx.expected && accepted == tx.expected do
      throw (IO.userError s!"{label}: expected={tx.expected} spec={spec} validator={accepted}")
    result := { result with
      calls := result.calls + 1
      accepted := result.accepted + (if accepted then 1 else 0)
      cancels := result.cancels + (if tx.action == "Cancel" then 1 else 0)
      maxSteps := max result.maxSteps steps }
  return result

end LedgerReplay

def main (args : List String) : IO Unit := do
  let limit ← match args with
    | [] => pure 5000000
    | [s] => match s.toNat? with
      | some n => pure n
      | none => throw (IO.userError "invalid CEK limit")
    | _ => throw (IO.userError "expected only an optional CEK limit")
  let payload ← (← IO.getStdin).readToEnd
  let json ← IO.ofExcept (Lean.Json.parse payload)
  let txs : Array LedgerReplay.Spend ← IO.ofExcept (Lean.fromJson? json)
  let mut stats : LedgerReplay.Stats := {}
  for tx in txs do
    stats ← LedgerReplay.check tx stats limit
  IO.println (Lean.toJson stats).compress
