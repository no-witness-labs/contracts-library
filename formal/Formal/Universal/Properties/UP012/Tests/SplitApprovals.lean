import Formal.Universal.Properties.UP012.Tests.SignerComparison
import Formal.Universal.Properties.UP012.Tests.SplitInputs

namespace Formal.Universal.Properties.UP012.Tests.SplitApprovals

open CardanoLedgerApi.V3 (ScriptContext validScriptContext)
open TxModels
open OutputAcceptance (Case)
open SplitInputs (Added added addedApplies)

/-- Keep every genuine split whose full context belongs to the original
    action family, including its fixed inputs, redeemer and approvals. -/
abbrev Inputs (pin : Case) :=
  {p : Added pin.target.2 // ∃ os, added pin.target.2 p = OrderActions.spend pin.target.2 pin.action os}

def context (pin : Case) (p : Inputs pin) : ScriptContext := added pin.target.2 p.val

def result (pin : Case) : Prop :=
  applicability validScriptContext (OutputAcceptance.accepts pin) (context pin) ∧
  statement validScriptContext (OutputAcceptance.accepts pin)
    (ContinuationCheck.rejects pin.target.1 Support.ledgerFuel) (context pin)

/-- The claim restricts to the intersection. Its premise needs a witness
    in that intersection, which the original two-output example cannot supply. -/
private theorem transfer (pin : Case) (support : PaymentSplit.gained pin)
    (all : statement validScriptContext (OutputAcceptance.accepts pin)
      (ContinuationCheck.rejects pin.target.1 Support.ledgerFuel)
      (OrderActions.spend pin.target.2 pin.action)) : result pin := by
  obtain ⟨p, eq, ⟨_, witness⟩⟩ := addedApplies pin support
  refine ⟨⟨⟨p, TargetedActions.threePayments, eq⟩, witness⟩, ?_⟩
  rintro ⟨q, outputs, same⟩
  unfold context
  rw [same]
  exact all outputs

set_option maxRecDepth 32768 in
theorem update : result .update :=
  transfer .update PaymentSplit.update SignerWidth.update.1

set_option maxRecDepth 32768 in
theorem ratify : result .ratify :=
  transfer .ratify PaymentSplit.ratify SignerWidth.ratify.1

end Formal.Universal.Properties.UP012.Tests.SplitApprovals
