import Formal.Universal.TxModels.Definitions.TxM015
import Formal.Universal.TxModels.VestingTypes

namespace Formal.Universal.TxModels.OrderActions

open CardanoLedgerApi.V3 (ScriptContext TxOut)
open PlutusCore.ByteString (ByteString)
open TxBuilder

inductive Action where
  | vault
  | cancel
  | update
  | ratify

private def bytes (size byte : Nat) : ByteString :=
  ⟨String.mk (List.replicate size (Char.ofNat byte))⟩

/-- These actions impose no order on their outputs. Hold the original spending
    inputs and approvals fixed, leaving the entire output list to the caller.
    The registered validity guard checks amounts, balance and other constraints. -/
def spend (targetHash : ByteString) (action : Action) (outputs : List TxOut) : ScriptContext :=
  let first := bytes 28 3
  let second := bytes 28 4
  let third := bytes 28 5
  let prevTx := bytes 32 10
  let own := fun value datum => input prevTx 0 (toScript targetHash value datum)
  let base : Spend := {
    own := own (ada 5200000) (.Constr 0 [.B first])
    outputs, signatories := [first], validFrom := 0
    fee := 200000, txId := bytes 32 11, redeemer := .Constr 0 [] }
  let committee := own (ada 5200000) (.Constr 0 [.B first, .B second, .B third])
  Spend.context (match action with
    | .vault => base
    | .cancel =>
      let name := bytes 1 1
      let datum := Vesting.vestingDatum first second name 10 0 100 200
      { base with
        own := own (adaAnd 3000000 Vesting.vestedPolicy name 10) datum
        others := [input prevTx 1 (toKey second (ada 2000000))]
        validFrom := 250, signatories := [second], redeemer := .Constr 1 [] }
    | .update => { base with own := committee, signatories := [first, second] }
    | .ratify => { base with
        own := committee, signatories := [first, second, third], redeemer := .Constr 1 [] })

/-- A distinct, balanced pair for each applicability search. The Cancel input
    carries ten vested tokens as well as ADA. -/
def orderWitness : Action → List TxOut
  | .cancel =>
    [toKey (bytes 28 4) (adaAnd 2800000 Vesting.vestedPolicy (bytes 1 1) 10),
     toKey (bytes 28 7) (ada 2000000)]
  | _ => TxM015.orderWitness

def outputOrderAllowed : List TxOut → List TxOut → Bool := fun _ _ => true

end Formal.Universal.TxModels.OrderActions
