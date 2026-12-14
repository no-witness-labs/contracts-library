import Formal.Universal.TxModels.Definitions.TxM019
import Formal.Universal.TxModels.OutputAcceptance
import Formal.Universal.Support.Continuations

namespace Formal.Universal.TxModels.ContinuationGuards

open CardanoLedgerApi.IsData.Class (toTerm)
open CardanoLedgerApi.V3 (ScriptContext TxOut)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open PlutusCore.ByteString (ByteString)
open Support (ledgerFuel rejectedWithin acceptance_excludes_rejection)
open Support.Continuations (redirectContinuations)
open OutputAcceptance (Case)

/-- These two guards must hold together on the same input for a continuation check. -/
def Unreachable (program : Program) (fuel : Nat) {A : Type} (context : A → ScriptContext) : Prop :=
  ∀ p, cekExecuteProgram program [toTerm (context p)] fuel = .Halt (.VCon .Unit) →
    ¬ rejectedWithin program [toTerm (redirectContinuations (context p))] fuel

/-- Redirection changes only the unrestricted output list. The same program
    therefore accepts the redirected context for these fixed spending inputs. -/
private theorem acceptedRedirect (c : Case) (hash : ByteString) :
    Unreachable c.target.1 ledgerFuel (OrderActions.spend hash c.action) := by
  intro outs _
  apply acceptance_excludes_rejection
  let changed := redirectContinuations (OrderActions.spend hash c.action outs)
  have closed : changed = OrderActions.spend hash c.action changed.scriptContextTxInfo.txInfoOutputs := by
    cases c <;> rfl
  change OutputAcceptance.accepts c changed
  rw [closed]
  exact OutputAcceptance.accepted c hash _

theorem vault (hash : ByteString) :
    Unreachable Case.vault.target.1 ledgerFuel (TxM019.context hash .spend) :=
  acceptedRedirect .vault hash

theorem referenceCancel (hash : ByteString) :
    Unreachable Case.referenceCancel.target.1 ledgerFuel (TxM019.context hash .cancel) :=
  acceptedRedirect .referenceCancel hash

theorem exampleCancel (hash : ByteString) :
    Unreachable Case.exampleCancel.target.1 ledgerFuel (TxM019.context hash .cancel) :=
  acceptedRedirect .exampleCancel hash

theorem update (hash : ByteString) :
    Unreachable Case.update.target.1 ledgerFuel (TxM019.context hash .update) :=
  acceptedRedirect .update hash

theorem ratify (hash : ByteString) :
    Unreachable Case.ratify.target.1 ledgerFuel (TxM019.context hash .ratify) :=
  acceptedRedirect .ratify hash

/-- Both receipt orders pay only key addresses, so redirection leaves every
    field unchanged. This argument works for any program and any common bound. -/
theorem receiptRedirect (hash : ByteString) (action : Receipt.Action) (p : Receipt.Leaves) :
    redirectContinuations (Receipt.context hash action p) = Receipt.context hash action p := by
  rcases p with ⟨_, _, _, _, first, _⟩
  cases first <;> rfl

private theorem receipt (program : Program) (fuel : Nat) (hash : ByteString) (action : Receipt.Action) :
    Unreachable program fuel (Receipt.context hash action) := by
  intro p accepted
  rw [receiptRedirect]
  exact acceptance_excludes_rejection program _ fuel accepted

theorem indexed (program : Program) (fuel : Nat) (hash : ByteString) :
    Unreachable program fuel (TxM019.context hash .indexed) :=
  receipt program fuel hash .indexed

theorem unordered (program : Program) (fuel : Nat) (hash : ByteString) :
    Unreachable program fuel (TxM019.context hash .unordered) :=
  receipt program fuel hash .unordered

end Formal.Universal.TxModels.ContinuationGuards
