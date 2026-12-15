import Formal.Universal.Properties.SharedContinuation
import Formal.Universal.Properties.UP008.Verify
import Formal.Universal.Properties.UP008.FirstJunk

namespace Formal.Universal.Properties.UP008

open Lean Elab Tactic Meta

/-- A stronger result on serialized inputs can prove the full implication.
    An error within 2,048 steps persists to the registered bound. -/
private def firstReturn : TacticM Bool := do
  let ns ← getCurrNamespace
  let program := mkIdent (ns ++ `program)
  let hash := mkIdent (ns ++ `targetScriptHash)
  let attempt ← `(tactic| refine (iff_true_intro (FirstJunk.applies $program 2048
      Support.ledgerFuel $hash (by decide) (by
        unfold FirstJunk.Certificate
        intro h k ref red datum stake own ins info fields outs ada policy name qty
        blaster))).2 ?_)
  if ← Support.trySolverCertificate attempt ``True "First output certificate" then
    logInfo "UP-008 proved explicit rejection for a funded first return"
    return true
  return false

elab "verifySharedJunk" tags:num* : tactic =>
  SharedContinuation.verify ``vacuous ``excluded ``refuted ``witnessed firstReturn (tags.toList.map (·.getNat))

end Formal.Universal.Properties.UP008
