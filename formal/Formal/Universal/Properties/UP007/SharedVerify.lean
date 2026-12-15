import Formal.Universal.Properties.SharedContinuation
import Formal.Universal.Properties.UP007.Verify
import Formal.Universal.Properties.UP007.FirstStake
import Formal.Universal.Properties.UP007.CheckTransition
import Formal.Universal.Properties.ContinuationRun

namespace Formal.Universal.Properties.UP007

open Lean Elab Tactic Meta

private def signedTransition (program hash : Ident) : TacticM Bool := do
  let proof ← `(tactic|
    set_option maxRecDepth 65536 in
    refine (iff_true_intro (HeadStake.applies $program
      (SignedTransition.certificate (by checkSignedTransition $program))
      $hash Support.ledgerFuel CardanoLedgerApi.V3.validScriptContext)).2 ?_)
  if ← ContinuationCheck.checked proof true then
    logInfo "UP-007 proved the first-output stake rule by equal-cost signer comparison"
    return true
  return false

/-- A stronger result on serialized inputs can prove the full implication.
    An error within 1,024 steps persists to the registered bound. -/
private def firstReturn (tags : List Nat) : TacticM Bool := do
  let ns ← getCurrNamespace
  let program := mkIdent (ns ++ `program)
  let hash := mkIdent (ns ++ `targetScriptHash)
  if ContinuationRun.transitionLayout tags then
    if ← signedTransition program hash then return true
  let attempt ← `(tactic| refine (iff_true_intro (FirstStake.applies $program 1024
      Support.ledgerFuel $hash CardanoLedgerApi.V3.validScriptContext (by decide) (by
        unfold FirstStake.Certificate
        intro h k ref red datum stake own ins info fields outs
        blaster))).2 ?_)
  if ← Support.trySolverCertificate attempt ``True "First output certificate" then
    logInfo "UP-007 proved explicit rejection for a changed first stake"
    return true
  return false

elab "verifySharedStake" tags:num* : tactic => do
  let hints := tags.toList.map (·.getNat)
  SharedContinuation.verify ``vacuous ``excluded ``refuted ``witnessed (firstReturn hints) hints

end Formal.Universal.Properties.UP007
