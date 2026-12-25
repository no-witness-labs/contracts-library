import Formal.Universal.TxModels.Runnable

namespace Formal.Universal.TxModels.TxM017

open CardanoLedgerApi.V3
open Formal.Universal.Workflow (Purpose)
open PlutusCore.Data (Data)

/-- V3 fields carried by the selected script purpose. -/
def Payload : Purpose → Type
  | .spend => TxOutRef × Option Datum
  | .mint => CurrencySymbol
  | .withdraw => Credential
  | .publish => Int × TxCert
  | .vote => Voter
  | .propose => Int × ProposalProcedure

def scriptInfo : (p : Purpose) → Payload p → ScriptInfo
  | .spend, (ref, datum) => .SpendingScript ref datum
  | .mint, policy => .MintingScript policy
  | .withdraw, cred => .RewardingScript cred
  | .publish, (idx, cert) => .CertifyingScript idx cert
  | .vote, voter => .VotingScript voter
  | .propose, (idx, proposal) => .ProposingScript idx proposal

/-- Transaction information and redeemer stay arbitrary for every purpose. -/
def ctx (p : Purpose) (input : TxInfo × Payload p) (redeemer : Data) : ScriptContext :=
  mkCtx input.1 redeemer (scriptInfo p input.2)

def metadata : Metadata := {
  id := "TxM-017"
  title := "Open V3 script-purpose contexts"
  plutus_version := "v3"
  description := "All six Plutus V3 script purposes with their ledger-defined fields, arbitrary transaction information and arbitrary redeemers. The family imposes no ledger-validity guard." }

def runnable : Runnable := {
  metadata
  context := ``ctx
  admission := .unparameterizedV3 }

end Formal.Universal.TxModels.TxM017
