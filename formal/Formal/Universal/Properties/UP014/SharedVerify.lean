import Formal.Universal.Properties.SharedContinuation
import Formal.Universal.Properties.UP014.Verify
import Formal.Universal.Properties.UP014.FirstDatum

namespace Formal.Universal.Properties.UP014

open Lean Elab Tactic Meta

/-- A stronger result on serialized inputs can prove the full implication.
    An error within 1,024 steps persists to the registered bound. -/
private def firstReturn : TacticM Bool := do
  let ns ← getCurrNamespace
  let program := mkIdent (ns ++ `program)
  let hash := mkIdent (ns ++ `targetScriptHash)
  let attempt ← `(tactic| refine (iff_true_intro (FirstDatum.applies $program 1024
      Support.ledgerFuel $hash CardanoLedgerApi.V3.validScriptContext (by decide) (by
        unfold FirstDatum.Certificate
        intro h k ref red datum stake value own ins info fields outs c1 c2 start finish recovery
        blaster))).2 ?_)
  if ← Support.trySolverCertificate attempt ``True "First output certificate" then
    logInfo "UP-014 proved explicit rejection for a changed first inline datum"
    return true
  return false

elab "verifySharedDatum" tags:num* : tactic =>
  SharedContinuation.verify ``vacuous ``excluded ``refuted ``witnessed firstReturn (tags.toList.map (·.getNat))

end Formal.Universal.Properties.UP014
