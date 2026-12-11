import Formal.Universal.TxModels.Receipt

namespace Formal.Universal.TxModels.ReceiptOrderPolicy

open CardanoLedgerApi.V3 (TxOut)

/-- Indexed receipt ordering puts the datum's primary payment key in the first output. -/
def indexed (p : Receipt.Leaves) : List TxOut → Bool
  | [] => false
  | first :: _ => first.txOutAddress.addressCredential == .PubKeyCredential p.primary

/-- Unordered receipts allow either payment order. -/
def unordered (_ : Receipt.Leaves) (_ : List TxOut) : Bool := true

/-- The Indexed rule reads the first actual payee. Payees and datum keys vary independently. -/
theorem indexed_on_receipt (hash) (action) (p : Receipt.Leaves) :
    indexed p (Receipt.context hash action p).scriptContextTxInfo.txInfoOutputs =
      ((if p.secondaryFirst then p.paidSecondary else p.paidPrimary) == p.primary) := by
  cases p with
  | mk _ _ _ _ order _ => cases order <;> rfl

theorem indexed_on_reversed_receipt (hash) (action) (p : Receipt.Leaves) :
    indexed p (Receipt.context hash action p).scriptContextTxInfo.txInfoOutputs.reverse =
      ((if p.secondaryFirst then p.paidPrimary else p.paidSecondary) == p.primary) := by
  cases p with
  | mk _ _ _ _ order _ => cases order <;> rfl

end Formal.Universal.TxModels.ReceiptOrderPolicy
