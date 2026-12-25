import Formal.Universal.TxModels.ContinuationProfiles
import Formal.Universal.TxModels.Definitions.TxM018
import Formal.Universal.TxModels.Definitions.TxM019

namespace Formal.Universal.TxModels.TxM021

open PlutusCore.ByteString (ByteString)
open CardanoLedgerApi.V3 (ScriptContext PubKeyHash)
open SpendingShape (Outputs)

/-- The datum contains three members. The redeemer independently proposes
    one outgoing and one incoming member. Approval and output layout vary. -/
structure Rotate where
  first : PubKeyHash
  second : PubKeyHash
  third : PubKeyHash
  outgoing : PubKeyHash
  incoming : PubKeyHash
  signers : List PubKeyHash
  outputs : Outputs

def rotate (hash : ByteString) (p : Rotate) : ScriptContext :=
  let bytes : Nat → ByteString := fun n => ⟨String.mk (List.replicate 32 (Char.ofNat n))⟩
  SpendingShape.context {
    script := hash, prevTx := bytes 10, txId := bytes 11
    datum := .Constr 0 [.B p.first, .B p.second, .B p.third]
    redeemer := .Constr 2 [.B p.outgoing, .B p.incoming]
    validFrom := 0, ownAda := 5200000, fee := 200000, outputs := p.outputs } p.signers

/-- Keep the Claim inputs, redeemer and signer. The selected hash and output
    layout supply the script credential and both splits of the available value. -/
def claimWide (hash : ByteString) (p : TxM007.ClaimLeaves × Outputs) : ScriptContext :=
  SpendingShape.context { TxM018.vestingClaim p.1 with script := hash, outputs := p.2 } [p.1.signer]

def Leaves : Profile → Type
  | .claimWide => TxM007.ClaimLeaves × Outputs
  | .rotate => Rotate
  | other => TxM019.Leaves other.action

def context (hash : ByteString) : (part : Profile) → Leaves part → ScriptContext
  | .claimWide => claimWide hash
  | .rotate => rotate hash
  | .spend => TxM019.context hash .spend
  | .claim => TxM019.context hash .claim
  | .cancel => TxM019.context hash .cancel
  | .indexed => TxM019.context hash .indexed
  | .unordered => TxM019.context hash .unordered
  | .update => TxM019.context hash .update
  | .ratify => TxM019.context hash .ratify

def metadata : Metadata := {
  id := "TxM-021"
  title := "Spending actions with continuation outputs"
  plutus_version := "v3"
  description := "The historical Claim keeps its symbolic script credential. Wider Claim and Rotate " ++
    "bind the target hash and allow one or two balanced key or script outputs with independent inline datums " ++
    "and optional staking keys. Spend, Cancel, Update and Ratify allow any outputs on fixed inputs. " ++
    "Both receipt actions pay two keys." }

def runnable : Runnable := {
  metadata, context := ``context, admission := .pinnedSpending (TxM019.profiles.flatMap Prod.fst)
  bindTargetHash := true }

end Formal.Universal.TxModels.TxM021
