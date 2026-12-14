import Blaster
import Formal.Universal.Properties.UP015.OrderPolicy
import Formal.Universal.Workflow.Declarative.Types
import Formal.Universal.TxModels.OrderProfiles

namespace Formal.Universal.Properties.UP015

open Formal.Universal.Workflow.Declarative (Model Component Goal)

open TxModels.TxM019 (Action actions profiles)

-- For a constant allow-all policy the baseline follows by reflexivity, and a
-- forbidden order is contradictory. Reduce only a fully proved case to True
-- or False. All other obligations go to Blaster in their original form.
macro "verifyOrderPolicy" : tactic =>
  `(tactic| (
    first
    | (refine (iff_true_intro ?_).2 ?_
       · intro p _ _
         rfl)
    | (refine (iff_true_intro ?_).2 ?_
       · intro p _ _ _ _ h
         cases h)
    | (refine (iff_false_intro ?_).2 ?_
       · rintro ⟨p, _, _, _, _, _, h⟩
         cases h)
    | skip
    blaster))

/-- Baseline and two separate guarded branches of the same order policy. -/
def policyChecks (allowed : String) (candidate : Option String) : Array Component := Id.run do
  let order := (``reversal).toString
  let withCandidate (plain hinted : Lean.Name) (args : Array String) : Goal :=
    if let some witness := candidate then
      ⟨hinted, #[witness] ++ args⟩
    else ⟨plain, args⟩
  let branch := fun (name flag : String) =>
    let args := #[order, allowed, flag, "validScriptContext", "(accepts {fuel})"]
    { name
      statement := ⟨``OrderPolicy.reorderBranch,
        #[order, allowed, flag, "validScriptContext", "(accepts {fuel})", "(rejects {fuel})"]⟩
      applicability := if flag == "true" then
        withCandidate ``OrderPolicy.applicability ``OrderPolicy.applicabilityWithCandidate args
        else some ⟨``OrderPolicy.applicability, args⟩
      optionalBranch := true : Component }
  return #[
    { name := "baseline"
      statement := ⟨``OrderPolicy.baseline, #[allowed, "validScriptContext", "(accepts {fuel})"]⟩
      applicability := withCandidate ``OrderPolicy.baselineWitness ``OrderPolicy.baselineWitnessWithCandidate
        #["validScriptContext", "(accepts {fuel})"] },
    branch "permitted" "true", branch "forbidden" "false"]

private def actionChecks (model : Model) (action : Action) : Array Component :=
  let allowed := (model.runnable.context.getPrefix.str "outputOrderAllowed").toString
  let suggestion := (``TxModels.OrderActions.orderWitness).toString
  let witness := match action with
    | .spend => some s!"({suggestion} .vault)"
    | .cancel | .update | .ratify =>
      some s!"({suggestion} .{action.name})"
    | _ => none
  (policyChecks s!"({allowed} .{action.name})" witness).map fun part =>
    { part with
      name := action.name ++ "_" ++ part.name
      contextArgument := some ("." ++ action.name)
      appliesTo := fun target => (actions target).contains action
      branchGroup := if part.optionalBranch then some action.name else none }

def run : Formal.Universal.Workflow.Declarative.PropertyRun := {
  models := #[{ id := "TxM-019", limitations := #[
    "Spend, Cancel, Update and Ratify vary all output lists on fixed accepted inputs.",
    "Claim preserves its symbolic spending credential. Other actions bind the selected program hash.",
    "Indexed requires the primary payment first. The seven other actions allow either order.",
    "Each action requires its own accepted baseline and a reachable nonidentity reversal."] }]
  statement := { definition := ``OrderPolicy.statement, arguments := #[] }
  components := fun model => profiles.flatMap fun (_, family) => family.flatMap (actionChecks model)
  proofTactic := "verifyOrderPolicy"
  applicabilityFirst := fun _ => true
  theoremPrefix := "orderPolicy"
  fuel := 1000000
  scope := "Check the accepted baseline's output order, then require bounded acceptance of a permitted reversal and explicit rejection of a forbidden reversal. " ++
    "Each reorder branch requires a nonidentity applicability witness. The CEK bound is 1,000,000 steps."
}

end Formal.Universal.Properties.UP015
