import Formal.Universal.Properties.ContinuationCheck
import Formal.Universal.Properties.SignerLoop
import Formal.Universal.Support.SolverCertificate
import Formal.Universal.TxModels.SharedOutputs

namespace Formal.Universal.Properties.SharedContinuation

open TxModels
open ContinuationCheck (bytes checked)
open Lean Elab Tactic Meta

/-- An optional first search point. The model still ranges over arbitrary
    datum and redeemer data, signatories and the full spending family. -/
def suggestion : TxM016.Leaves := {
  prevTx := bytes 32 1, txId := bytes 32 2
  datum := .Constr 0 [], redeemer := .Constr 0 [], validFrom := 0
  ownAda := 5200000, fee := 200000
  outputs := .one (.continuation (.Constr 0 [])), signers := [] }

/-- The actual proof must match the generated program and entire statement.
    A concrete check may only establish applicability or refute the claim. -/
private def reduce (vacuous excluded refuted witnessed : Name)
    (onReachable : TacticM Bool) : TacticM Bool := do
  let goal ← getMainTarget
  let main := goal.isForall
  let some domain := (if let .forallE _ t _ _ := goal then some t else goal.getAppArgs[0]?)
    | return false
  unless ← isDefEq domain (mkConst ``TxM016.Leaves) do return false
  let ns ← getCurrNamespace
  let program := mkIdent (ns ++ `program)
  let hash := mkIdent (ns ++ `targetScriptHash)
  let lemma := mkIdent (if main then refuted else witnessed)
  let proof ← `(term| $lemma $program _ _ _ suggestion (by native_decide))
  let attempt ← if main then `(tactic| refine (iff_false_intro $proof).2 ?_)
    else `(tactic| refine (iff_true_intro $proof).2 ?_)
  if ← checked attempt (!main) then
    logInfo "Shared continuation checked a single script return"
    return true
  if main then
    -- An established guard rules out output independence. This probe only
    -- selects a proof attempt. The linked witness job remains separate.
    let witness := mkIdent witnessed
    let before ← saveState
    let reached ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
      evalTactic (← `(tactic| have := $witness $program Support.ledgerFuel
        CardanoLedgerApi.V3.validScriptContext (TxM016.spend $hash) suggestion (by native_decide)))
      unless (← getUnsolvedGoals).length == 1 do throwError "unfinished applicability probe"
    before.restore
    if reached then return ← onReachable
  let close := mkIdent (if main then vacuous else excluded)
  -- Try the equal-cost loop proof before asking the solver to unfold
  -- arbitrarily long signer lists. This never changes the CEK allowance.
  let loop ← `(term| $close $program _ _ _ (by proveSignerLoopExclusion $program))
  let attempt ← if main then `(tactic| refine (iff_true_intro $loop).2 ?_)
    else `(tactic| refine (iff_false_intro $loop).2 ?_)
  let bounded ← `(tactic| set_option maxRecDepth 32768 in
    set_option maxHeartbeats 26000000 in $attempt:tactic)
  if ← checked bounded main then
    logInfo "Shared continuation proved equal-cost signer search after redirect"
    return true
  let guard ← `(term| SharedOutputs.unreachable $program _ $hash (by
    unfold SharedOutputs.Independent SharedOutputs.envelope
    constructor
    · intro input refs redeemer purpose rest before after
      blaster
    · intro input other refs redeemer purpose rest before after
      blaster))
  let claim ← `(term| $close $program _ _ _ $guard)
  let reduction ← if main then `(tactic| refine (iff_true_intro $claim).2 ?_)
    else `(tactic| refine (iff_false_intro $claim).2 ?_)
  if ← Support.trySolverCertificate reduction (if main then ``True else ``False)
      "Shared output independence" then
    logInfo "Shared continuation proved redirect rejection unreachable"
    return true
  return false

def verify (vacuous excluded refuted witnessed : Name)
    (onReachable : TacticM Bool := pure false) : TacticM Unit := do
  unless ← reduce vacuous excluded refuted witnessed onReachable do
    ContinuationCheck.unfoldProfile
    logInfo "Shared continuation checking the original full goal"
  evalTactic (← `(tactic| blaster))

end Formal.Universal.Properties.SharedContinuation
