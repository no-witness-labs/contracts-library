import Formal.Universal.TxModels.Definitions.TxM009
import Formal.Universal.TxModels.Definitions.TxM018
import Formal.Universal.Workflow.Preparation.Compatibility

namespace Formal.Universal.TxModels.TxM020

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.ByteString (ByteString)
open Formal.Universal.Workflow (TargetDescription)

inductive Profile where
  | claim | cancel | keyDatum | shared
  deriving DecidableEq

def profiles : Array Profile := #[.claim, .cancel, .keyDatum, .shared]

def Profile.name : Profile → String
  | .claim => "claim"
  | .cancel => "cancel"
  | .keyDatum => "keyDatum"
  | .shared => "shared"

/-- The outer model has already admitted an unparameterized V3 spending program.
    Each narrower profile retains its previous pin or schema requirement. -/
def skipReason (part : Profile) (target : TargetDescription) : Option String :=
  match part with
  | .claim | .cancel =>
    if TxM018.admitsVesting target then none
    else some s!"The {part.name} profile requires a pinned linear-vesting program."
  | .keyDatum =>
    match Workflow.Preparation.Compatibility.check target TxM009.inputs with
    | .ok () => none
    | .error reason => some s!"The keyDatum profile requires compatible spending inputs: {reason}"
  | .shared => none

def Leaves : Profile → Type
  | .claim => TxM007.ClaimLeaves
  | .cancel => TxM008.CancelLeaves
  | .keyDatum => TxM009.SpendLeaves
  | .shared => TxM016.Leaves

def singlePayout (p : TxM009.SpendLeaves) : SpendingShape.Shape := {
  script := p.script, prevTx := p.prevTx, txId := p.txId, validFrom := p.validFrom
  ownAda := p.inputAda, fee := p.fee, datum := .Constr 0 [.B p.owner], redeemer := .Constr 0 []
  outputs := .one (.key p.recipient) }

/-- All four profiles use the same spending geometry. Only the shared inputs
    bind the script hash. Each one-signer profile keeps its symbolic credential. -/
def spend (hash : ByteString) : (part : Profile) → Leaves part → ScriptContext
  | .claim => TxM018.spend hash .claim
  | .cancel => TxM018.spend hash .cancel
  | .keyDatum => fun p => SpendingShape.context (singlePayout p) [p.signer]
  | .shared => TxM018.spend hash .shared

def metadata : Metadata := {
  id := "TxM-020"
  title := "Shared spending and single-signer profiles"
  plutus_version := "v3"
  description := "The shared profile binds the program hash and varies the signer list, datum, redeemer, " ++
    "optional fee input and one or two balanced outputs. Pinned vesting Claim and Cancel and schema-compatible " ++
    "key-datum spends use a sole signer and symbolic script credential. The key-datum profile keeps owner, " ++
    "signer and recipient independent." }

def runnable : Runnable := {
  metadata, context := ``spend, admission := .unparameterizedSpendingV3, bindTargetHash := true }

end Formal.Universal.TxModels.TxM020
