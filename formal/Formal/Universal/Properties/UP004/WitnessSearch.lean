import Formal.Universal.Properties.SpendingSearch
import Blaster
import Formal.Universal.Properties.UP004.Definition
import Formal.Universal.Support.Execution
import Formal.Universal.TxModels.Definitions.TxM023

namespace Formal.Universal.Properties.UP004

open CardanoLedgerApi.V3 (ScriptContext findOwnInput)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.CekMachine (State initialState applyParams cekExecuteProgram)
open PlutusCore.UPLC.Term (Program)
open Formal.Universal.Support (rejectedWithin runFor)
open Formal.Universal.TxModels
open TxM016 (Leaves candidates)

private def key (n : Nat) : ByteString := ⟨String.mk (List.replicate 28 (Char.ofNat n))⟩

/-- Eight action-preserving variations of the shared model's panel baselines. -/
def rejectionPairs : List (Leaves × Leaves) :=
  let vault := candidates[0]'(by decide)
  let claim := candidates[1]'(by decide)
  let cancel := candidates[2]'(by decide)
  let indexed := candidates[3]'(by decide)
  let unordered := candidates[4]'(by decide)
  let update := candidates[5]'(by decide)
  let ratify := candidates[6]'(by decide)
  let rotate := candidates[7]'(by decide)
  let outsider := key 1
  let vestingWrongSigner := fun (p : Leaves) =>
    { p with signers := [outsider], feeInput := p.feeInput.map (fun (_, amount) => (outsider, amount))
             outputs := match p.outputs with
               | .one _ => .one (.key outsider)
               | .two first amount quantity _ => .two first amount quantity (.key outsider) }
  [(vault, {vault with signers := [outsider]}),
   (claim, vestingWrongSigner claim),
   (cancel, vestingWrongSigner cancel),
   (indexed, {indexed with outputs := .two (.key (key 4)) 2000000 0 (.key (key 3))}),
   (unordered, {unordered with outputs := .two (.key (key 3)) 3000000 0 (.key (key 7))}),
   (update, {update with signers := [key 3]}),
   (ratify, {ratify with signers := [key 3, key 4]}),
   (rotate, {rotate with outputs := .one (.continuation rotate.datum)})]

private def searchPairs : List (Leaves × Leaves) :=
  let single := candidates[0]'(by decide)
  rejectionPairs ++ [(single, {single with feeInput := some (key 3, 1000000)})]

def terminal (program : Program) (fuel : Nat) (ctx : ScriptContext) : Option State :=
  let .Program _ body := program
  runFor (initialState (applyParams body [toTerm ctx])) fuel

private def isUnit : Option State → Bool
  | some (.Halt (.VCon .Unit)) => true
  | _ => false

def isRejection : Option State → Bool
  | some .Error => true
  | some (.Halt (.VCon .Unit)) => false
  | some (.Halt _) => true
  | _ => false

theorem explicitReject (program : Program) (fuel : Nat) (ctx : ScriptContext)
    (h : isRejection (terminal program fuel ctx) = true) :
    rejectedWithin program [toTerm ctx] fuel := by
  cases program with
  | Program ver body =>
    unfold rejectedWithin
    unfold terminal at h
    split at h <;> simp_all [isRejection]
    all_goals split at * <;> simp_all

private def sameInput (a b : ScriptContext) : Bool :=
  a.scriptContextScriptInfo == b.scriptContextScriptInfo && findOwnInput a == findOwnInput b

private def sameSpend (a b : ScriptContext) : Bool :=
  sameInput a b && a.scriptContextRedeemer == b.scriptContextRedeemer

private def differentAction (a b : ScriptContext) : Bool :=
  sameInput a b && a.scriptContextRedeemer != b.scriptContextRedeemer

/-- Vary only the destination. Both transactions spend the same input. -/
def returnPair : Leaves × Leaves :=
  let p := candidates[0]'(by decide)
  ({p with outputs := .one (.continuation p.datum)}, p)

/-- TxM-016 uses this redeemer both in ScriptContext and in the spending map. -/
def withTag (tag : Nat) : Leaves :=
  { candidates[0]'(by decide) with redeemer := .Constr tag [] }

/-- Embed each historical probe without changing either validity interval. -/
def liftPair (pair : Leaves × Leaves) : TxM023.Leaves × TxM023.Leaves :=
  (⟨pair.1, none⟩, ⟨pair.2, none⟩)

private theorem fromPair (program : Program) (fuel : Nat) (valid : ScriptContext → Bool)
    (context : TxM023.Leaves → ScriptContext) (related : ScriptContext → ScriptContext → Bool)
    (pair : TxM023.Leaves × TxM023.Leaves)
    (_ : valid (context pair.1) = true ∧ isUnit (terminal program fuel (context pair.1)) = true ∧
         related (context pair.1) (context pair.2) = true)
    (hv : valid (context pair.2) = true) (hr : isRejection (terminal program fuel (context pair.2)) = true) :
    statement valid (fun ctx => rejectedWithin program [toTerm ctx] fuel) context :=
  ⟨pair.2, hv, explicitReject _ _ _ hr⟩

/-- A uniform unit result rules out explicit rejection for both interval
    shapes. Validity is unnecessary for this stronger sufficient condition. -/
private theorem noRejection (program : Program) (fuel : Nat) (valid : ScriptContext → Bool)
    (h : ByteString)
    (allUnit : ∀ hash p, cekExecuteProgram program [toTerm (TxM023.spend hash p)] fuel = .Halt (.VCon .Unit)) :
    ¬ statement valid (fun c => rejectedWithin program [toTerm c] fuel) (TxM023.spend h) :=
  fun ⟨p, _, rejected⟩ => Support.acceptance_excludes_rejection _ _ _ (allUnit h p) rejected

open Lean Elab Tactic

private def tryUniformUnit : TacticM Bool := do
  let before ← saveState
  let ns ← getCurrNamespace
  let program := mkIdent (ns ++ `program)
  let hash := mkIdent (ns ++ `targetScriptHash)
  let attempt ← `(tactic| set_option maxRecDepth 16384 in
    set_option maxHeartbeats 8000000 in
      refine (iff_false_intro (noRejection $program Support.ledgerFuel
        CardanoLedgerApi.V3.validScriptContext $hash (by
          rintro h ⟨base, _ | n⟩ <;> rfl))).2 ?_)
  let solved ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
    evalTactic attempt
    let [g] ← getUnsolvedGoals | throwError "unfinished uniform unit proof"
    unless ← Meta.isDefEq (← g.getType) (mkConst ``False) do throwError "unexpected unit proof result"
  unless solved do before.restore
  return solved

private def tryPair (pair : Term) (same : Bool) : TacticM Bool := do
  let relation := mkIdent (if same then ``sameSpend else ``differentAction)
  let attempt ← `(tactic| exact fromPair _ _ _ _ $relation $pair
    (by native_decide) (by native_decide) (by native_decide))
  tryTactic <| Term.withoutErrToSorry <| withoutRecover do
    evalTactic attempt
    unless (← getGoals).isEmpty do throwError "incomplete rejection witness"

/-- Prefer a rejection on the same spend. The first declared tag also
    anchors comparisons with each other fieldless alternative, in either
    direction. Only a checked pair earns the cross-action diagnostic. -/
elab "verifyUP004" args:num* : tactic => do
  for n in [:searchPairs.length] do
    let i := Syntax.mkNumLit (toString n)
    if ← tryPair (← `(term| liftPair (searchPairs[$i]'(by decide)))) true then
      logInfo m!"UP-004 TxM-023 verified accepted baseline and same-action rejection {n}"
      logInfo m!"UP-004 TxM-023 verified native witness {n}"
      return
  -- Keep the historical unpaired witness index at searchPairs.length.
  if ← tryPair (← `(term| liftPair returnPair)) true then
    logInfo "UP-004 TxM-023 verified same-action rejection after changing a script return to a key payment"
    logInfo m!"UP-004 TxM-023 verified native witness {searchPairs.length + 1}"
    return
  let (record, actions) : List Nat × List Nat := match args.toList.map (·.getNat) with
    | 0 :: actions => ([], actions)
    | 1 :: fields =>
      let layout := Workflow.Preparation.Compatibility.SimpleRecord.unpack fields
      (fields, (layout.map Workflow.Preparation.Compatibility.SimpleRecord.Layout.actions).getD [])
    | _ => ([], [])
  let tags := actions.toArray.map fun tag => Syntax.mkNumLit (toString tag)
  let inputs := quote record
  for n in [:(SpendingSearch.variations record).length] do
    let i := Syntax.mkNumLit (toString n)
    if ← tryPair (← `(term| (SpendingSearch.variations $inputs)[$i]'(by native_decide))) true then
      let label := if actions.isEmpty then "exclusive end" else "inline datum"
      logInfo m!"UP-004 TxM-023 verified same-action rejection after changing the {label}"
      logInfo m!"UP-004 TxM-023 verified native witness {searchPairs.length + 2 + 2 * tags.size + n}"
      return
  if let some first := tags[0]? then
    for other in tags.extract 1 tags.size, i in [0:tags.size] do
      for (a, b) in [(first, other), (other, first)], j in [:2] do
        if ← tryPair (← `(term| liftPair (withTag $a, withTag $b))) false then
          logInfo m!"UP-004 TxM-023 verified cross-action rejection from tag {a.getNat} to tag {b.getNat}"
          logInfo m!"UP-004 TxM-023 verified native witness {searchPairs.length + 2 + 2 * i + j}"
          return
  let solved ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
    evalTactic (← `(tactic| exact ⟨⟨candidates[0]'(by decide), none⟩, by native_decide,
      explicitReject _ _ _ (by native_decide)⟩))
    unless (← getGoals).isEmpty do throwError "incomplete rejection witness"
  if solved then
    logInfo "UP-004 TxM-023 verified explicit rejection without an accepted baseline"
    logInfo m!"UP-004 TxM-023 verified native witness {searchPairs.length}"
    return
  logInfo "UP-004 TxM-023 searching the full model"
  if ← tryUniformUnit then
    logInfo "UP-004 TxM-023 proved unit on every spend for both upper-bound shapes"
  evalTactic (← `(tactic| blaster))

end Formal.Universal.Properties.UP004
