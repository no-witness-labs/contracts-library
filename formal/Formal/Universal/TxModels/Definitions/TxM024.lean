import Formal.Universal.TxModels.TimedProfiles
import Formal.Universal.TxModels.Definitions.TxM023

namespace Formal.Universal.TxModels.TxM024

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.ByteString (ByteString)

def Leaves : Profile → Type
  | .claim => TxM020.Leaves .claim
  | .cancel => TxM020.Leaves .cancel
  | .keyDatum => TxM020.Leaves .keyDatum
  | .shared => TxM020.Leaves .shared
  | .timed => TxM023.Leaves

def spend (hash : ByteString) : (part : Profile) → Leaves part → ScriptContext
  | .claim => TxM020.spend hash .claim
  | .cancel => TxM020.spend hash .cancel
  | .keyDatum => TxM020.spend hash .keyDatum
  | .shared => TxM020.spend hash .shared
  | .timed => TxM023.spend hash

def metadata : Metadata := {
  id := "TxM-024"
  title := "Shared spending with optional validity end and retained action profiles"
  plutus_version := "v3"
  description := "The two pinned vesting programs keep the original open-ended shared profile. " ++
    "Other admitted programs use TxM-023 with an optional finite exclusive end. " ++
    "Claim and Cancel retain their vesting pins. Only the signer rule uses the " ++
    "schema-compatible key-datum profile. All three narrow profiles keep a symbolic script credential." }

def runnable : Runnable := {
  metadata, context := ``spend, admission := .unparameterizedSpendingV3, bindTargetHash := true }

end Formal.Universal.TxModels.TxM024
