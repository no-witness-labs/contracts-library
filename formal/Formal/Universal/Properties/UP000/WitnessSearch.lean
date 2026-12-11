import Blaster
import Formal.Universal.Properties.UP000.Definition
import Formal.Universal.TxModels.Definitions.TxM016
import PlutusCore.UPLC

namespace Formal.Universal.Properties.UP000
open PlutusCore.UPLC.CekMachine (State)
open CardanoLedgerApi.V3 (ScriptContext)
open Formal.Universal.TxModels.TxM016 (Leaves candidates twoKeyPayments)

private structure PaymentAmounts where
  ownAda : Int
  fee : Int
  validFrom : Int
  firstAda : Int

private def PaymentAmounts.leaves (p : PaymentAmounts) : Leaves :=
  twoKeyPayments p.ownAda p.fee p.validFrom p.firstAda

private def twoPaymentContext (ctx : Leaves → ScriptContext) (p : PaymentAmounts) : ScriptContext :=
  ctx p.leaves

/-- An accepted member of the two-payment subfamily witnesses the original existential. -/
private theorem ofTwoPayments (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop)
    (ctx : Leaves → ScriptContext) :
    statement valid accepts (twoPaymentContext ctx) → statement valid accepts ctx :=
  fun ⟨p, h⟩ => ⟨p.leaves, h⟩

private def isUnit : State → Bool
  | .Halt (.VCon .Unit) => true
  | _ => false

private theorem unitSound (s : State) (h : isUnit s = true) : s = .Halt (.VCon .Unit) := by
  unfold isUnit at h
  split at h <;> first | rfl | contradiction

open Lean Elab Tactic in
/-- Prove UP-000 by exhibiting a model-valid transaction that reaches unit on
the supplied program at its declared bound. After the concrete examples, try
symbolic two-payment transactions, then the entire original family. -/
elab "verifyUP000" : tactic => do
  for n in [:candidates.length] do
    let i := Syntax.mkNumLit (toString n)
    let attempt ← `(tactic| exact ⟨candidates[$i]'(by decide),
      by native_decide, unitSound _ (by native_decide)⟩)
    let solved ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
      evalTactic attempt
      unless (← getGoals).isEmpty do throwError "incomplete witness"
    if solved then
      logInfo m!"UP-000 TxM-016 verified native witness {n}"
      return
  let before ← saveState
  let solved ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
    evalTactic (← `(tactic| apply ofTwoPayments; unfold statement; blaster))
    unless (← getUnsolvedGoals).isEmpty do throwError "incomplete symbolic witness search"
  if solved then
    logInfo "UP-000 TxM-016 proved existence in the symbolic two-payment search"
    return
  -- Discard diagnostics from the subfamily before checking the full existential.
  before.restore
  logInfo "UP-000 TxM-016 searching the full model"
  evalTactic (← `(tactic| blaster))
end Formal.Universal.Properties.UP000
