import Formal.Universal.TxModels.Runnable
import Formal.Universal.TxModels.SpendingShape
import Formal.Universal.TxModels.VestingTypes

namespace Formal.Universal.TxModels.TxM016

open CardanoLedgerApi.V3 (PubKeyHash ScriptContext)
open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open SpendingShape (Asset Outputs Shape)

/-- Transaction fields independent of the program selected for verification. -/
structure Leaves where
  prevTx : ByteString
  txId : ByteString
  datum : Data
  redeemer : Data
  validFrom : Int
  ownAda : Int
  fee : Int
  asset : Option Asset := none
  feeInput : Option (PubKeyHash × Int) := none
  outputs : Outputs
  signers : List PubKeyHash

def Leaves.shape (p : Leaves) (targetHash : ByteString) : Shape := {
  script := targetHash, prevTx := p.prevTx, txId := p.txId
  datum := p.datum, redeemer := p.redeemer, validFrom := p.validFrom
  ownAda := p.ownAda, fee := p.fee, asset := p.asset, feeInput := p.feeInput
  outputs := p.outputs }

/-- The actual script hash binds the input and every script continuation. -/
def spend (targetHash : ByteString) (p : Leaves) : ScriptContext :=
  SpendingShape.context (p.shape targetHash) p.signers

private def bytes (size octet : Nat) : ByteString :=
  ⟨String.mk (List.replicate size (Char.ofNat octet))⟩

private def singlePayment : Leaves := {
  prevTx := bytes 32 10, txId := bytes 32 11, validFrom := 0
  ownAda := 5200000, fee := 200000, datum := .Constr 0 [.B (bytes 28 3)], redeemer := .Constr 0 []
  outputs := .one (.key (bytes 28 4)), signers := [bytes 28 3] }

/-- Two key payments from one ADA input. The second output receives the remainder. -/
def twoKeyPayments (ownAda fee validFrom firstAda : Int) : Leaves :=
  let first := bytes 28 3
  let second := bytes 28 4
  { singlePayment with
    ownAda, fee, validFrom
    datum := .Constr 0 [.B first, .B second], signers := [bytes 28 2]
    outputs := .two (.key first) firstAda 0 (.key second) }

/-- Concrete starting points for witness search. Every target receives the same list;
    the datum, redeemer, signers and outputs in the model itself are independent. -/
def candidates : List Leaves :=
  let first := bytes 28 3
  let second := bytes 28 4
  let third := bytes 28 5
  let incoming := bytes 28 6
  let vault := singlePayment
  let name := bytes 1 1
  let vesting := Vesting.vestingDatum first second name 10 0 100 200
  let claim := { vault with
    datum := vesting, validFrom := 50, ownAda := 3000000
    asset := some ⟨Vesting.vestedPolicy, name, 10⟩, feeInput := some (first, 2000000)
    outputs := .two (.continuation vesting) 2000000 5 (.key first) }
  let cancel := { claim with
    redeemer := .Constr 1 [], validFrom := 250, feeInput := some (second, 2000000)
    outputs := .one (.key second), signers := [second] }
  let indexed := twoKeyPayments 5200000 200000 0 3000000
  let unordered := { indexed with redeemer := .Constr 1 [] }
  let update := { vault with
    datum := .Constr 0 [.B first, .B second, .B third], signers := [first, second]
    outputs := .one (.key first) }
  let ratify := { update with redeemer := .Constr 1 [], signers := [first, second, third] }
  let rotate := { update with
    redeemer := .Constr 2 [.B second, .B incoming], signers := [first, second, third, incoming]
    outputs := .one (.continuation (.Constr 0 [.B first, .B incoming, .B third])) }
  [vault, claim, cancel, indexed, unordered, update, ratify, rotate]

def metadata : Metadata := {
  id := "TxM-016"
  title := "Hash-bound spending with balanced outputs"
  plutus_version := "v3"
  description := "One script input with an inline datum, an optional ADA key input, and one or two balanced outputs. " ++
    "The script input and continuations use the selected program's hash. Datum, redeemer, signers, output destinations, " ++
    "values, fees and lower time bound vary. The family supports ADA and at most one additional asset." }

def runnable : Runnable := {
  metadata, context := ``spend, admission := .unparameterizedSpendingV3, bindTargetHash := true }

end Formal.Universal.TxModels.TxM016
