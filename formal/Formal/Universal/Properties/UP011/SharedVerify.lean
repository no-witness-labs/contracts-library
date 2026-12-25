import Formal.Universal.Properties.SharedContinuation
import Formal.Universal.Properties.UP011.Verify
import Formal.Universal.Properties.UP011.FirstPayment
import Formal.Universal.Properties.UP011.HeadPayment
import Formal.Universal.Properties.UP007.CheckTransition
import Formal.Universal.Properties.ContinuationRun

namespace Formal.Universal.Properties.UP011

open Lean Elab Tactic Meta

/-- First compare both paths at equal fuel. On a miss, try the older
    sufficient condition of an explicit error within 1,024 steps. -/
private def firstReturn (tags : List Nat) : TacticM Bool := do
  let ns ← getCurrNamespace
  let program := mkIdent (ns ++ `program)
  let hash := mkIdent (ns ++ `targetScriptHash)
  if ContinuationRun.transitionLayout tags then
    let proof ← `(tactic|
      set_option maxRecDepth 65536 in
      refine (iff_true_intro (HeadPayment.applies $program
        (UP007.SignedTransition.certificate (by checkSignedTransition $program))
        $hash Support.ledgerFuel CardanoLedgerApi.V3.validScriptContext)).2 ?_)
    if ← ContinuationCheck.checked proof true then
      logInfo "UP-011 proved rejection by equal-cost signer and payment comparison"
      return true
  let attempt ← `(tactic| refine (iff_true_intro (FirstPayment.applies $program 1024
      Support.ledgerFuel $hash CardanoLedgerApi.V3.validScriptContext (by decide) (by
        unfold FirstPayment.Certificate
        intro h k ref red datum stake own ins info fields outs
        blaster))).2 ?_)
  if ← Support.trySolverCertificate attempt ``True "First output certificate" then
    logInfo "UP-011 proved explicit rejection for a changed first payment credential"
    return true
  return false

elab "verifySharedPayment" tags:num* : tactic => do
  let hints := tags.toList.map (·.getNat)
  SharedContinuation.verify ``vacuous ``excluded ``refutedShared ``witnessed (firstReturn hints) hints

end Formal.Universal.Properties.UP011
