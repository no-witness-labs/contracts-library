import Formal.Universal.Properties.SharedContinuation
import Formal.Universal.Properties.UP008.Verify
import Formal.Universal.Properties.UP008.HeadValue
import Formal.Universal.Properties.UP007.CheckTransition
import Formal.Universal.Properties.ContinuationRun

namespace Formal.Universal.Properties.UP008

open Lean Elab Tactic Meta

/-- Compare signer costs and first-output values when the transition proof fits.
    Otherwise try the independent 2,048-step sufficient condition. -/
private def firstReturn (tags : List Nat) : TacticM Bool := do
  let ns ← getCurrNamespace
  let program := mkIdent (ns ++ `program)
  let hash := mkIdent (ns ++ `targetScriptHash)
  if ContinuationRun.transitionLayout tags then
    let proof ← `(tactic|
      set_option maxRecDepth 65536 in
      refine (iff_true_intro (HeadValue.applies $program (by checkSignedTransition $program)
        $hash Support.ledgerFuel CardanoLedgerApi.V3.validScriptContext)).2 ?_)
    if ← ContinuationCheck.checked proof true then
      logInfo "UP-008 proved rejection by equal-cost signer and value comparison"
      return true
  let attempt ← `(tactic| refine (iff_true_intro (FirstJunk.applies $program 2048
      Support.ledgerFuel $hash (by decide) (by
        unfold FirstJunk.Certificate
        intro h k ref red datum stake own ins info fields outs ada policy name qty
        blaster))).2 ?_)
  if ← Support.trySolverCertificate attempt ``True "First output certificate" then
    logInfo "UP-008 proved explicit rejection for a funded first return"
    return true
  return false

elab "verifySharedJunk" tags:num* : tactic => do
  let hints := tags.toList.map (·.getNat)
  SharedContinuation.verify ``vacuous ``excluded ``refuted ``witnessed (firstReturn hints) hints

end Formal.Universal.Properties.UP008
