import Formal.Universal.Properties.SharedContinuation
import Formal.Universal.Properties.UP014.Verify
import Formal.Universal.Properties.UP014.FirstDatum
import Formal.Universal.Properties.UP014.HeadDatum
import Formal.Universal.Properties.ContinuationRun

namespace Formal.Universal.Properties.UP014

open Lean Elab Tactic Meta

/-- The paired proof checks the final datum comparison at equal fuel.
    A different sufficient condition uses a fixed 1,024-step error bound. -/
private def firstReturn (tags : List Nat) : TacticM Bool := do
  let ns ← getCurrNamespace
  let program := mkIdent (ns ++ `program)
  let hash := mkIdent (ns ++ `targetScriptHash)
  if ContinuationRun.transitionLayout tags then
    let proof ← `(tactic|
      set_option maxRecDepth 65536 in
      refine (iff_true_intro (HeadDatum.applies $program (by checkDatumTransition $program)
        $hash Support.ledgerFuel CardanoLedgerApi.V3.validScriptContext)).2 ?_)
    if ← ContinuationCheck.checked proof true then
      logInfo "UP-014 proved rejection by equal-cost signer and datum comparison"
      return true
  let attempt ← `(tactic| refine (iff_true_intro (FirstDatum.applies $program 1024
      Support.ledgerFuel $hash CardanoLedgerApi.V3.validScriptContext (by decide) (by
        unfold FirstDatum.Certificate
        intro h k ref red datum stake value own ins info fields outs c1 c2 start finish recovery
        blaster))).2 ?_)
  if ← Support.trySolverCertificate attempt ``True "First output certificate" then
    logInfo "UP-014 proved explicit rejection for a changed first inline datum"
    return true
  return false

elab "verifySharedDatum" tags:num* : tactic => do
  let hints := tags.toList.map (·.getNat)
  SharedContinuation.verify ``vacuous ``excluded ``refuted ``witnessed (firstReturn hints) hints

end Formal.Universal.Properties.UP014
