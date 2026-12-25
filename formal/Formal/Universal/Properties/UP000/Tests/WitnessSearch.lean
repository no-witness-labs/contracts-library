import Formal.Universal.Properties.UP000.Definition
import Formal.Universal.Properties.UP000.WitnessSearch

namespace Formal.Universal.Properties.UP000.Tests.WitnessSearch

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.UPLC.CekMachine (State)
open Formal.Universal.TxModels.TxM023 (Leaves spend)

private def candidates := SpendingSearch.candidates []

/-- Vary only the fee to exercise the symbolic payment search. -/
private def byFee (p : Leaves) : ScriptContext :=
  spend "hash" ⟨{ (candidates[0]'(by decide)).base with fee := p.base.fee }, none⟩

/-- Synthetic acceptance succeeds exactly at zero fee. -/
private def feeResult (ctx : ScriptContext) : State :=
  if ctx.scriptContextTxInfo.txInfoFee == 0 then .Halt (.VCon .Unit) else .Error

private def syntheticValid (_ : ScriptContext) : Bool := true

private def acceptsZeroFee (ctx : ScriptContext) : Prop :=
  feeResult ctx = .Halt (.VCon .Unit)

example : candidates.all (fun p => (byFee p).scriptContextTxInfo.txInfoFee != 0) := by
  native_decide

-- The route and solver observation belong to this theorem.
/--
info: UP-000 TxM-023 proved existence in the symbolic two-payment search
---
info: ✅ Valid
-/
#guard_msgs (info, error, ordering := sorted) in
example : statement syntheticValid acceptsZeroFee byFee := by
  unfold statement
  verifyUP000

private def unsignedResult (ctx : ScriptContext) : State :=
  if ctx.scriptContextTxInfo.txInfoSignatories.isEmpty then .Halt (.VCon .Unit) else .Error

private def acceptsUnsigned (ctx : ScriptContext) : Prop :=
  unsignedResult ctx = .Halt (.VCon .Unit)

example : candidates.all (fun p => !p.base.signers.isEmpty) := by native_decide

example (ownAda fee validFrom firstAda : Int) :
    unsignedResult (spend "hash"
      ⟨Formal.Universal.TxModels.TxM016.twoKeyPayments ownAda fee validFrom firstAda, none⟩) = .Error := rfl

-- The failed numeric search must leave no falsification or error on the full goal.
/--
info: UP-000 TxM-023 searching the full model
---
info: ✅ Valid
-/
#guard_msgs (info, error, ordering := sorted) in
example : statement syntheticValid acceptsUnsigned (spend "hash") := by
  unfold statement
  verifyUP000

-- Four list fields and nine tags add at most eight suggestions, in declaration order.
example :
    let extra := (suggestions [6, 4, 1, 1, 1, 1, 17, 0, 4, 9, 1, 8, 7, 5, 3]).drop candidates.length
    extra.map (fun p => p.base.redeemer) == [17, 0, 4, 9, 1, 8, 7, 5].map (fun n => .Constr n []) := by
  native_decide

-- Reuse the common validity starts only after trying every fieldless action.
-- The rest of each suggested transaction stays identical at each start.
example :
    let extra := (suggestions [6, 4, 2, 0, 2, 0, 17, 4]).drop candidates.length
    let starts := (candidates.map fun p => p.base.validFrom).eraseDups
    let initial := extra.take 2
    starts.length > 1 && initial.map (fun p => p.base.redeemer) == [.Constr 17 [], .Constr 4 []] &&
      extra.map (spend "hash") == starts.flatMap fun t =>
        initial.map fun p => spend "hash" {p with base := {p.base with validFrom := t}} := by
  native_decide

-- Time variations share the existing eight-example limit. Without integers
-- the schema adds just the original example for each tag.
example :
    let full := suggestions [6, 4, 0, 0, 0, 2, 17, 0, 4, 9, 1, 8, 7, 5, 3]
    let plain := suggestions [6, 4, 0, 0, 0, 0, 17, 4]
    full.length == candidates.length + 8 && plain.length == candidates.length + 2 := by
  native_decide

-- Sparse constructor indices are independent of field positions and signer count.
private def mixed := suggestions [6, 0, 4, 0, 0, 0, 2, 17, 0, 2, 1, 2, 11, 2, 0, 2]

example :
    let extra := mixed.drop candidates.length
    extra.length == 8 && extra.any fun p =>
      match p.base.datum, p.base.redeemer, p.base.signers with
      | .Constr 6 [.B x, .B y, .B z, .I n], .Constr 11 [.B w, .I m], [a, b] =>
          x != y && z != w && n == m && a == x && b == y
      | _, _, _ => false := by
  native_decide

-- A malformed payload description must not produce a partial set of actions.
example : [[6, 0, 1, 0, 2, 2, 1], [6, 0, 1, 0, 2, 0, 2, 1, 0],
    [6, 0, 1, 0, 2, 1, 99]].all (fun tags => (suggestions tags).length == candidates.length) := by
  native_decide

-- Integer position, sparse tags and key order come from the layout.
example :
    fundedLayout? [6, 4, 0, 2, 0, 0, 17, 41] ==
      some (6, [some 0, none, some 1, some 2], [17, 41]) &&
    fundedLayout? [5, 3, 0, 0, 2, 9, 8, 7, 6, 5, 4, 3, 2, 1] ==
      some (5, [some 0, some 1, none], [9, 8, 7, 6, 5, 4, 3, 2]) := by
  native_decide

example : [[6, 4, 0, 0, 0, 2], [6, 4, 0, 2, 0, 2, 17], [6, 4, 0, 0, 1, 2, 17],
    [6, 2, 0, 2, 17], [6, 0, 3, 0, 0, 2, 17, 1, 2]].all
      (fun tags => (fundedLayout? tags).isNone) := by native_decide

private def fundedAction (ctx : ScriptContext) : Prop :=
  ctx.scriptContextTxInfo.txInfoInputs.length = 2 ∧ ctx.scriptContextRedeemer = .Constr 41 []

-- No common example has this tag. Native four-field suggestions have one input.
/--
info: UP-000 TxM-023 proved existence in the symbolic funded record search
---
info: ✅ Valid
-/
#guard_msgs (info, error, ordering := sorted) in
example : statement syntheticValid fundedAction (spend "hash") := by
  unfold statement
  verifyUP000 6 4 0 2 0 0 17 41

-- Tag 41 is absent. Only the next search can choose a zero fee.
private def tagOrZeroFee (ctx : ScriptContext) : Prop :=
  ctx.scriptContextRedeemer = .Constr 41 [] ∨ ctx.scriptContextTxInfo.txInfoFee = 0

/--
info: UP-000 TxM-023 proved existence in the symbolic two-payment search
---
info: ✅ Valid
-/
#guard_msgs (info, error, ordering := sorted) in
example : statement syntheticValid tagOrZeroFee (spend "hash") := by
  unfold statement
  verifyUP000 6 4 0 2 0 0 17

-- A miss with a well-formed wider hint still reaches the original existential.
/--
info: UP-000 TxM-023 searching the full model
---
info: ✅ Valid
-/
#guard_msgs (info, error, ordering := sorted) in
example : statement syntheticValid acceptsUnsigned (spend "hash") := by
  unfold statement
  verifyUP000 6 4 0 0 0 2 17

open Lean Elab Tactic Meta
open CardanoLedgerApi.IsData.Class (toTerm)
open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open PlutusCore.UPLC.Term (Program)

/-- A schema suggestion may help find a witness. The lack of an
    applicable schema never removes the original eight examples. -/
example : (SpendingSearch.candidates []).length = TxModels.TxM016.candidates.length := rfl

example : (SpendingSearch.windows [6, 2, 2, 2]).length = 9 ∧
    (SpendingSearch.windows [6, 2, 2, 2]).all (fun p => p.extra == some 1) = true := by
  native_decide

example : (SpendingSearch.records [6, 2, 0, 1, 17, 3]).any
    (fun p => p.redeemer == .Constr 17 []) = true := by native_decide

private def yes : Program := .Program (.Version 1 1 0) (.Lam "context" (.Const .Unit))
private def accepts (ctx : ScriptContext) : Prop :=
  cekExecuteProgram yes [toTerm ctx] 1000000 = .Halt (.VCon .Unit)
private def unsigned (ctx : ScriptContext) : Bool := ctx.scriptContextTxInfo.txInfoSignatories.isEmpty

theorem rawAcceptance (ctx : ScriptContext) : accepts ctx := by rfl

elab "checkUP000Miss" : tactic => do
  let before ← getGoals
  let statement ← getMainTarget
  if ← tryNoWitness then throwError "failed to detect accepting program"
  unless before == (← getGoals) && statement == (← getMainTarget) do
    throwError "changed original goal"
  logInfo "Rejected the negative shortcut and preserved the exact goal"

/--
info: Rejected the negative shortcut and preserved the exact goal
-/
#guard_msgs (info, error) in
theorem checkedMiss : statement unsigned accepts (spend "hash") := by
  unfold statement
  checkUP000Miss
  exact ⟨⟨{ (candidates[0]'(by decide)).base with signers := [] }, none⟩, rfl, rawAcceptance _⟩

end Formal.Universal.Properties.UP000.Tests.WitnessSearch
