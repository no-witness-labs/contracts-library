import Formal.Universal.Properties.UP013.VestingRange.Universal
import Formal.Universal.Properties.UP013.WitnessSearch

namespace Formal.Universal.Properties.UP013.VestingRange

open Lean Meta Elab Tactic

/-- Recheck the generated program, then require the theorem to discharge the
    actual goal. Applicability has its own module and its own independent proof. -/
elab "verifyVestingRange" : tactic => do
  let ns ← getCurrNamespace
  let program := mkConst (ns ++ `program)
  let hash := mkIdent (ns ++ `targetScriptHash)
  for pin in [``SharedVesting.Artifact.reference, ``SharedVesting.Artifact.example] do
    if ← isDefEq program (mkApp (mkConst ``SharedVesting.Artifact.program) (mkConst pin)) then
      let artifact := mkIdent pin
      let proof ← `(tactic| refine (iff_true_intro (sharedRange $artifact $hash)).2 ?_)
      if ← checkedResidual proof ``True then
        logInfo m!"UP-013 shared vesting theorem applied to {pin}"
        evalTactic (← `(tactic| blaster))
        return
  evalTactic (← `(tactic| verifyUP013))

end Formal.Universal.Properties.UP013.VestingRange
