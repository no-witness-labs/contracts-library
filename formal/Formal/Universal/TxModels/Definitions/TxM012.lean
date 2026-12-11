import Formal.Universal.TxModels.ReceiptOrderPolicy

namespace Formal.Universal.TxModels.TxM012

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.ByteString (ByteString)

def indexed (targetHash : ByteString) (p : Receipt.Leaves) : ScriptContext :=
  Receipt.context targetHash .indexed p

/-- Ordering rule for UP-015, supplied by this action model. -/
def outputOrderAllowed : Receipt.Leaves → List CardanoLedgerApi.V3.TxOut → Bool := ReceiptOrderPolicy.indexed

def metadata : Metadata := {
  id := "TxM-012"
  title := "Distribution receipt (Indexed)"
  plutus_version := "v3"
  description := "Distribution receipt Indexed spend with redeemer Constr 0 []. " ++ Receipt.description }

def runnable : Runnable := {
  metadata, context := ``indexed, admission := Receipt.admission, bindTargetHash := true }

end Formal.Universal.TxModels.TxM012
