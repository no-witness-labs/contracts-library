import Formal.Universal.Properties.UP012.Tests.SplitInputs

/-! Test-only applicability method for the executable split model. -/

namespace Formal.Universal.Properties.UP012.Tests.SplitReuse

open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.ByteString (ByteString)
open TxModels
open ContinuationCheck (bytes unitSound)

/-- The same input and its edit qualify in the widened family. -/
theorem lift (hash : ByteString) (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop)
    (h : applicability valid accepts (TxM016.spend hash)) :
    applicability valid accepts (SplitInputs.spend hash) := by
  obtain ⟨p,w⟩ := h
  exact ⟨⟨p,none⟩, w⟩

open Lean Elab Tactic Meta in
/-- Try only the finite list. Running the old solver here could spend
    the whole pairing deadline before the wider goal gets a chance. -/
elab "reuseSplitWitness" : tactic => do
  for n in [:removalCandidates.length] do
    let i := Syntax.mkNumLit (toString n)
    let attempt ← `(tactic| refine (iff_true_intro (lift _ _ _
      (premises_apply _ _ _ (removalCandidates[$i]'(by decide))
        (by native_decide) (unitSound _ (by native_decide)) (by native_decide)
        (by native_decide)))).2 ?_)
    let found ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
      evalTactic attempt
      let [goal] ← getUnsolvedGoals | throwError "expected one residual goal"
      unless ← isDefEq (← goal.getType) (mkConst ``True) do throwError "incomplete witness"
    if found then
      logInfo m!"UP-012 reused shared applicability witness {n}"
      return
  throwError "no earlier witness qualified"

/-- One example of the added shape. All premises are checked on the
    generated target. The amount and recipient are free in the theorem. -/
private def divided : SplitInputs.Leaves :=
  ⟨TxM016.twoKeyPayments 5200000 200000 0 2000000, some ⟨bytes 28 9, 1500000⟩⟩

macro "trySplitWitness" : tactic =>
  `(tactic| first
    | reuseSplitWitness
    | refine (iff_true_intro (premises_apply _ _ _ divided
        (by native_decide) (unitSound _ (by native_decide))
        (by native_decide) (by native_decide))).2 ?_)

/-- If the finite probes miss, the next method sees the original, full goal. -/
macro "verifySplitWith " fallback:tactic : tactic =>
  `(tactic| first | trySplitWitness; blaster | $fallback:tactic)

open Lean Elab Tactic in
/-- The timed generator appends numeric witness hints. Parse the fallback
    using the loaded UP-012 grammar so the original no-argument form also works. -/
elab "verifySplitSupport" tags:num* : tactic => do
  let args := tags.toList.map fun tag => toString tag.getNat
  let source := String.intercalate " " ("verifyUP012" :: args)
  let .ok fallback := Parser.runParserCategory (← getEnv) `tactic source
    | throwError "unexpected UP-012 proof arguments"
  -- The executor attributes diagnostics by declaration line. The parsed
  -- string starts on line one, so keep the caller's original range.
  let fallback := fallback.copyHeadTailInfoFrom (← getRef)
  evalTactic (← `(tactic| verifySplitWith $(⟨fallback⟩):tactic))

end Formal.Universal.Properties.UP012.Tests.SplitReuse
