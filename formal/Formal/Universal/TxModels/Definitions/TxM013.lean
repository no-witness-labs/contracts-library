import Formal.Universal.TxModels.Receipt

namespace Formal.Universal.TxModels.TxM013

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.ByteString (ByteString)

def unordered (targetHash : ByteString) (p : Receipt.Leaves) : ScriptContext :=
  Receipt.context targetHash .unordered p

def metadata : Metadata := {
  id := "TxM-013"
  title := "Distribution receipt (Unordered)"
  plutus_version := "v3"
  description := "Distribution receipt Unordered spend with redeemer Constr 1 []. " ++ Receipt.description }

def runnable : Runnable := {
  metadata, context := ``unordered, admission := Receipt.admission, bindTargetHash := true }

end Formal.Universal.TxModels.TxM013
