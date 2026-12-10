import Formal.Universal.TxModels.Common

/-! A spending context with one script input, an optional ADA fee input and one or two balanced outputs. -/

set_option autoImplicit false

namespace Formal.Universal.TxModels.SpendingShape

open CardanoLedgerApi.V3 (PubKeyHash ScriptContext TxOut Value)
open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open TxBuilder

structure Asset where
  policy : ByteString
  name : ByteString
  quantity : Int

inductive Destination where
  | key (recipient : PubKeyHash)
  | continuation (inlineDatum : Data)
  | stakedContinuation (inlineDatum : Data) (stakeKey : PubKeyHash)

def Destination.continuationAt (datum : Data) : Option PubKeyHash → Destination
  | none => .continuation datum
  | some stakeKey => .stakedContinuation datum stakeKey

inductive Outputs where
  | one (recipient : Destination)
  | two (first : Destination) (firstAda firstQuantity : Int) (last : Destination)

structure Shape where
  script : ByteString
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

def outputValue (asset : Option Asset) (lovelace quantity : Int) : Value :=
  match asset with
  | none => ada lovelace
  | some token => adaAnd lovelace token.policy token.name quantity

private def makeOutput (s : Shape) (dest : Destination) (lovelace quantity : Int) : TxOut :=
  let value := outputValue s.asset lovelace quantity
  match dest with
  | .key key => toKey key value
  | .continuation datum => toScript s.script value datum
  | .stakedContinuation datum key =>
      ⟨⟨.ScriptCredential s.script, some (.StakingHash (.PubKeyCredential key))⟩,
       value, .OutputDatum datum, none⟩

/-- The final output receives the remaining ADA and asset quantity. The caller supplies
    signers independently and uses the property's validity predicate for eligible contexts. -/
def context (s : Shape) (signers : List PubKeyHash) : ScriptContext :=
  let total := (s.asset.map Asset.quantity).getD 0
  let own := input s.prevTx 0 (toScript s.script (outputValue s.asset s.ownAda total) s.datum)
  let (others, availableAda) := match s.feeInput with
    | none => ([], s.ownAda)
    | some (key, amount) => ([input s.prevTx 1 (toKey key (ada amount))], s.ownAda + amount)
  let outputs := match s.outputs with
    | .one dest => [makeOutput s dest (availableAda - s.fee) total]
    | .two first amount quantity last =>
        [makeOutput s first amount quantity,
         makeOutput s last (availableAda - amount - s.fee) (total - quantity)]
  Spend.context {
    own, others, outputs, signatories := signers, validFrom := s.validFrom
    fee := s.fee, txId := s.txId, redeemer := s.redeemer }

end Formal.Universal.TxModels.SpendingShape
