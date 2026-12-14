import Formal.Universal.TxModels.OrderProfiles
import Formal.Universal.TxModels.Definitions.TxM007
import Formal.Universal.TxModels.ReceiptOrderPolicy

namespace Formal.Universal.TxModels.TxM019

open CardanoLedgerApi.V3 (ScriptContext TxOut)
open PlutusCore.ByteString (ByteString)

/-- Keep the complete symbolic inputs of the order-sensitive shapes. For
    actions with fixed spending inputs the output list itself is the variable. -/
def Leaves : Action → Type
  | .claim => TxM007.ClaimLeaves
  | .indexed | .unordered => Receipt.Leaves
  | .rotate => TxM014.Leaves
  | .spend | .cancel | .update | .ratify => List TxOut

def context (hash : ByteString) : (action : Action) → Leaves action → ScriptContext
  | .spend => OrderActions.spend hash .vault
  | .claim => TxM007.claim
  | .cancel => OrderActions.spend hash .cancel
  | .indexed => Receipt.context hash .indexed
  | .unordered => Receipt.context hash .unordered
  | .update => OrderActions.spend hash .update
  | .ratify => OrderActions.spend hash .ratify
  | .rotate => TxM014.rotate hash

/-- Only Indexed requires the datum's primary recipient in position zero. -/
def outputOrderAllowed : (action : Action) → Leaves action → List TxOut → Bool
  | .indexed => ReceiptOrderPolicy.indexed
  | _ => fun _ _ => true

def metadata : Metadata := {
  id := "TxM-019"
  title := "Spending actions with output-order policies"
  plutus_version := "v3"
  description := "Check each admitted action on its own original and reversed outputs. " ++
    "Spend, Cancel, Update and Ratify allow all output lists on fixed inputs. " ++
    "Claim, Indexed, Unordered and Rotate preserve the earlier symbolic two-output families. " ++
    "Claim retains a symbolic script credential. Other actions use the selected program hash." }

def runnable : Runnable := {
  metadata, context := ``context, admission := .pinnedSpending (profiles.flatMap Prod.fst)
  bindTargetHash := true }

end Formal.Universal.TxModels.TxM019
