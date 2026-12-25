import Formal.Universal.Support.SolverCertificate
import Formal.Universal.Properties.UP013.Definition

namespace Formal.Universal.Properties.UP013

open CardanoLedgerApi.V3 (ScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open PlutusCore.UPLC.Term (Program)
open Formal.Universal.Support (noRawUnit trySolverCertificate)

private theorem vacuousClaim {A : Type} (program : Program) (fuel : Nat)
    (valid : ScriptContext → Bool) (rejects : ScriptContext → Prop) (ctx : A → ScriptContext)
    (h : noRawUnit program fuel) :
    statement valid (fun c => cekExecuteProgram program [toTerm c] fuel = .Halt (.VCon .Unit)) rejects ctx :=
  fun _ _ accepted => False.elim (h _ accepted)

private theorem noApplicability {A : Type} (program : Program) (fuel : Nat)
    (valid : ScriptContext → Bool) (ctx : A → ScriptContext) (h : noRawUnit program fuel) :
    ¬ applicability valid (fun c => cekExecuteProgram program [toTerm c] fuel = .Halt (.VCon .Unit)) ctx :=
  fun ⟨_, _, accepted, _⟩ => h _ accepted

open Lean Elab Tactic Meta in
def tryRangeVacuity (isMain : Bool) (profile := "shared") : TacticM Bool := do
  let attempt ← if isMain then
    `(tactic| refine (iff_true_intro (vacuousClaim _ _ _ _ _ (by unfold noRawUnit; intro d; blaster))).2 ?_)
  else
    `(tactic| refine (iff_false_intro (noApplicability _ _ _ _ (by unfold noRawUnit; intro d; blaster))).2 ?_)
  let found ← trySolverCertificate attempt (if isMain then ``True else ``False)
    "UP-013 auxiliary nonacceptance proof"
  if found then logInfo m!"UP-013 {profile} proved no serialized input can reach unit"
  return found

end Formal.Universal.Properties.UP013
