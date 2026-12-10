import Formal.Universal.Properties.UP012.SignerPosition
import Formal.Universal.TxModels.Definitions.TxM007
import Formal.Universal.TxModels.Definitions.TxM008
import Formal.Universal.TxModels.Definitions.TxM009

/-! An experimental spending family with one script input, an optional ADA fee input,
and one or two outputs. Each action selects a layout before varying its leaves.
The equations below compare the entire context with the registered spending models. -/

set_option autoImplicit false

namespace Formal.Universal.Workflow.Tests.TxModels.SpendingShape

open CardanoLedgerApi.V3 (PubKeyHash ScriptContext TxOut Value)
open CardanoLedgerApi.IsData.Class.IsData (toData)
open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open Formal.Universal.Properties.UP012 (dropSignerAt)
open Formal.Universal.Support (withSignatories)
open Formal.Universal.TxModels
open Formal.Universal.TxModels.TxBuilder
open Formal.Universal.TxModels.Vesting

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

private def outputValue (asset : Option Asset) (lovelace quantity : Int) : Value :=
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

def singlePayout (p : TxM009.SpendLeaves) : Shape := {
  script := p.script, prevTx := p.prevTx, txId := p.txId, validFrom := p.validFrom
  ownAda := p.inputAda, fee := p.fee, datum := .Constr 0 [.B p.owner], redeemer := .Constr 0 []
  outputs := .one (.key p.recipient) }

def vestingClaim (p : TxM007.ClaimLeaves) : Shape :=
  let datum := vestingDatum p.beneficiary p.locker p.name p.total p.start p.finish p.recovery
  { script := p.script, prevTx := p.prevTx, txId := p.txId, validFrom := p.now
    ownAda := p.scriptAda, fee := p.fee, datum, redeemer := toData Types.VestingRedeemer.Claim
    asset := some ⟨vestedPolicy, p.name, p.total⟩, feeInput := some (p.signer, p.feeInputAda)
    outputs := .two (.continuation datum) p.keptAda p.kept (.key p.signer) }

def vestingCancel (p : TxM008.CancelLeaves) : Shape := {
  script := p.script, prevTx := p.prevTx, txId := p.txId, validFrom := p.now
  ownAda := p.scriptAda, fee := p.fee
  datum := vestingDatum p.beneficiary p.locker p.name p.total p.start p.finish p.recovery
  redeemer := toData Types.VestingRedeemer.Cancel, asset := some ⟨vestedPolicy, p.name, p.total⟩
  feeInput := some (p.signer, p.feeInputAda), outputs := .one (.key p.signer) }

/-- Choosing the registered signer recovers the original context. Any other signer list
    changes precisely the signatory field, including when a key also funds or receives an output. -/
theorem singlePayout_exact (p : TxM009.SpendLeaves) (keys : List PubKeyHash) :
    context (singlePayout p) keys = withSignatories (TxM009.spend p) keys := rfl

theorem vestingClaim_exact (p : TxM007.ClaimLeaves) (keys : List PubKeyHash) :
    context (vestingClaim p) keys = withSignatories (TxM007.claim p) keys := rfl

theorem vestingCancel_exact (p : TxM008.CancelLeaves) (keys : List PubKeyHash) :
    context (vestingCancel p) keys = withSignatories (TxM008.cancel p) keys := rfl

/-- With two key outputs the first receives the chosen amount and the second receives the remaining ADA. -/
theorem twoPayments (s : Shape) (first last : PubKeyHash) (amount : Int) (keys : List PubKeyHash) :
    let receipt := { s with asset := none, feeInput := none, outputs := .two (.key first) amount 0 (.key last) }
    (context receipt keys).scriptContextTxInfo.txInfoOutputs =
      [toKey first (ada amount), toKey last (ada (s.ownAda - amount - s.fee))] := rfl

/-- In the rotation layout the successor receives the balance at the spent script with its selected datum. -/
theorem oneContinuation (s : Shape) (next : Data) (keys : List PubKeyHash) :
    let rotation := { s with asset := none, feeInput := none, outputs := .one (.continuation next) }
    (context rotation keys).scriptContextTxInfo.txInfoOutputs =
      [toScript s.script (ada (s.ownAda - s.fee)) next] := rfl

/-- Both outputs keep the input's payment credential. Each chooses its own stake
    and inline datum, and the second receives the residual ADA and asset quantity. -/
theorem twoContinuations (s : Shape) (d₁ d₂ : Data) (k₁ k₂ : Option PubKeyHash)
    (a q : Int) (keys : List PubKeyHash) :
    let shape := {s with outputs := .two (.continuationAt d₁ k₁) a q (.continuationAt d₂ k₂)}
    let out (d : Data) (k : Option PubKeyHash) (v : Value) : TxOut :=
      ⟨⟨.ScriptCredential s.script, k.map (fun h => .StakingHash (.PubKeyCredential h))⟩,
       v, .OutputDatum d, none⟩
    let available := match s.feeInput with | none => s.ownAda | some (_, f) => s.ownAda + f
    (context shape keys).scriptContextTxInfo.txInfoOutputs =
      [out d₁ k₁ (outputValue s.asset a q),
       out d₂ k₂ (outputValue s.asset (available - a - s.fee) ((s.asset.map Asset.quantity).getD 0 - q))] := by
  cases s with
  | mk _ _ _ _ _ _ _ _ _ feeInput _ =>
    cases feeInput <;> cases k₁ <;> cases k₂ <;> rfl

/-- Removing the first signer through the UP-012 mutation retains the other transaction fields. -/
theorem dropFirstSigner (s : Shape) (first : PubKeyHash) (rest : List PubKeyHash) :
    dropSignerAt 0 (context s (first :: rest)) = context s rest := rfl

end Formal.Universal.Workflow.Tests.TxModels.SpendingShape
