import Formal.Universal.Properties.SharedContinuation
import Formal.Universal.Properties.UP007.Verify
import Formal.Universal.Properties.UP007.FirstStake

namespace Formal.Universal.Properties.UP007

open Lean Elab Tactic Meta

/-- A stronger result on serialized inputs can prove the full implication.
    An error within 1,024 steps persists to the registered bound. -/
private def firstReturn : TacticM Bool := do
  let ns ← getCurrNamespace
  let program := mkIdent (ns ++ `program)
  let hash := mkIdent (ns ++ `targetScriptHash)
  let attempt ← `(tactic| refine (iff_true_intro (FirstStake.applies $program 1024
      Support.ledgerFuel $hash CardanoLedgerApi.V3.validScriptContext (by decide) (by
        unfold FirstStake.Certificate
        intro h k ref red datum stake own ins info fields outs
        blaster))).2 ?_)
  if ← Support.trySolverCertificate attempt ``True "First output certificate" then
    logInfo "UP-007 proved explicit rejection for a changed first stake"
    return true
  return false

elab "verifySharedStake" tags:num* : tactic =>
  SharedContinuation.verify ``vacuous ``excluded ``refuted ``witnessed firstReturn (tags.toList.map (·.getNat))

end Formal.Universal.Properties.UP007
