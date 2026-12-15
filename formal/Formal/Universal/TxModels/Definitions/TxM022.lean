import Formal.Universal.TxModels.Definitions.TxM021

namespace Formal.Universal.TxModels.TxM022

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.ByteString (ByteString)

/-- Keep the original input type for every specialized and shared profile. -/
inductive Profile : Type → Type 1 where
  | pinned (part : TxM021.Profile) : Profile (TxM021.Leaves part)
  | shared : Profile TxM016.Leaves

def context (hash : ByteString) ⦃A : Type⦄ : Profile A → A → ScriptContext
  | .pinned part => TxM021.context hash part
  | .shared => TxM016.spend hash

def metadata : Metadata := {
  id := "TxM-022"
  title := "Continuation actions with shared spending fallback"
  plutus_version := "v3"
  description := "Pinned spending programs keep their TxM-021 action families, including the symbolic script credential of Claim. " ++
    "Other unparameterized V3 programs declaring spending use the TxM-016 family with the target script hash, " ++
    "raw datum and redeemer, an optional fee input, variable signers and one or two balanced outputs." }

def runnable : Runnable := {
  metadata, context := ``context, admission := .unparameterizedSpendingV3, bindTargetHash := true }

end Formal.Universal.TxModels.TxM022
