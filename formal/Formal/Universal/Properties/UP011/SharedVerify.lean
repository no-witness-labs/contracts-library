import Formal.Universal.Properties.SharedContinuation
import Formal.Universal.Properties.UP011.Verify
import Formal.Universal.Properties.UP011.FirstPayment

namespace Formal.Universal.Properties.UP011

open Lean Elab Tactic Meta

/-- A stronger result on serialized inputs can prove the full implication.
    An error within 1,024 steps persists to the registered bound. -/
private def firstReturn : TacticM Bool := do
  let ns ← getCurrNamespace
  let program := mkIdent (ns ++ `program)
  let hash := mkIdent (ns ++ `targetScriptHash)
  let attempt ← `(tactic| refine (iff_true_intro (FirstPayment.applies $program 1024
      Support.ledgerFuel $hash CardanoLedgerApi.V3.validScriptContext (by decide) (by
        unfold FirstPayment.Certificate
        intro h k ref red datum stake own ins info fields outs
        blaster))).2 ?_)
  if ← Support.trySolverCertificate attempt ``True "First output certificate" then
    logInfo "UP-011 proved explicit rejection for a changed first payment credential"
    return true
  return false

elab "verifySharedPayment" tags:num* : tactic =>
  SharedContinuation.verify ``vacuous ``excluded ``refutedShared ``witnessed firstReturn (tags.toList.map (·.getNat))

end Formal.Universal.Properties.UP011
