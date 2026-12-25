import Formal.Universal.Properties.ContinuationCheck
import Formal.Universal.Properties.SpendingSearch
import Formal.Universal.Properties.SignerLoop
import Formal.Universal.Properties.ScheduledSigner
import Formal.Universal.Properties.ContinuationRun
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

open PlutusCore.UPLC.Term (Program)
open PlutusCore.ByteString (ByteString)
open CardanoLedgerApi.V3 (validScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open Support.Continuations
open ContinuationCheck (isUnit errors)

/-- Candidate selection is a heuristic. The actual theorem independently
    checks every guard, including the validity of the specific edit. -/
private def recordCandidate (program : Program) (hash : ByteString) (tags : List Nat) : TxModels.TxM016.Leaves :=
  ((SpendingSearch.records tags).find? fun p =>
    let c := TxModels.TxM016.spend hash p
    (firstContinuation? c).isSome && validScriptContext c &&
    isUnit (cekExecuteProgram program [toTerm c] Support.ledgerFuel) &&
    errors program Support.ledgerFuel (redirectContinuations c)).getD
    suggestion

/-- The actual proof must match the generated program and entire statement.
    A concrete check may only establish applicability or refute the claim. -/
private def reduce (vacuous excluded refuted witnessed : Name) (hints : List Nat)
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
  let mut probes := [((← `(term| suggestion)), "a single script return")]
  if !(SpendingSearch.records hints).isEmpty then
    let tags := quote hints
    probes := probes ++ [((← `(term| recordCandidate $program $hash $tags)), "a declared record")]
  let mut hasWitness := false
  for (candidate, label) in probes do
    let proof ← `(term| $lemma $program _ _ _ $candidate (by native_decide))
    let attempt ← if main then `(tactic| refine (iff_false_intro $proof).2 ?_)
      else `(tactic| refine (iff_true_intro $proof).2 ?_)
    if ← checked attempt (!main) then
      logInfo m!"Shared continuation checked {label}"
      return true
    if main && !hasWitness then
      -- A checked guard rules out output independence. Keep the witness
      -- job separate. This probe never proves the implication.
      let witness := mkIdent witnessed
      let before ← saveState
      let reached ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
        evalTactic (← `(tactic| have := $witness $program Support.ledgerFuel
          CardanoLedgerApi.V3.validScriptContext (TxM016.spend $hash) $candidate (by native_decide)))
        unless (← getUnsolvedGoals).length == 1 do throwError "unfinished applicability probe"
      before.restore
      hasWitness := reached
  if hasWitness then return ← onReachable
  let close := mkIdent (if main then vacuous else excluded)
  -- Try the equal-cost loop proof before asking the solver to unfold
  -- arbitrarily long signer lists. This never changes the CEK allowance.
  let mut loops := [(← `(tactic| proveSignerLoopExclusion $program), "signer search")]
  if ContinuationRun.scheduledLayout hints then
    loops := loops ++ [(← `(tactic| proveScheduledSignerExclusion $program), "scheduled signer search")]
  for (proof, label) in loops do
    let loop ← `(term| $close $program _ _ _ (by $proof:tactic))
    let attempt ← if main then `(tactic| refine (iff_true_intro $loop).2 ?_)
      else `(tactic| refine (iff_false_intro $loop).2 ?_)
    let bounded ← `(tactic| set_option maxRecDepth 32768 in
      set_option maxHeartbeats 26000000 in $attempt:tactic)
    if ← checked bounded main then
      logInfo m!"Shared continuation proved equal-cost {label} after redirect"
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
    (onReachable : TacticM Bool := pure false) (hints : List Nat := []) : TacticM Unit := do
  unless ← reduce vacuous excluded refuted witnessed hints onReachable do
    ContinuationCheck.unfoldProfile
    logInfo "Shared continuation checking the original full goal"
  evalTactic (← `(tactic| blaster))

end Formal.Universal.Properties.SharedContinuation
