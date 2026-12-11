import Formal.Universal.Properties.UP015.OrderPolicy
import Formal.Universal.Workflow.Declarative.Types

namespace Formal.Universal.Properties.UP015

open Formal.Universal.Workflow.Declarative (Model Component Goal)

/-- The model exports its policy beside its context builder. Generated Lean checks
    the policy against that builder’s input type. -/
private def policyChecks (model : Model) : Array Component := Id.run do
  let allowed := (model.runnable.context.getPrefix.str "outputOrderAllowed").toString
  let order := (``reversal).toString
  let withCandidate (plain hinted : Lean.Name) (args : Array String) : Goal :=
    if model.runnable.metadata.id == "TxM-015" then
      ⟨hinted, #[(model.runnable.context.getPrefix.str "orderWitness").toString] ++ args⟩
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

/-- Register the three equivalent components of order-policy compliance. -/
def run : Formal.Universal.Workflow.Declarative.PropertyRun := {
  models := #[
    { id := "TxM-007", limitations := #[
      "The pinned vesting Claim family permits either order of its continuation and payout outputs. It has one signer and one vested asset."] },
    { id := "TxM-012", limitations := #[
      "The pinned Indexed receipt action requires the primary named key at output zero."] },
    { id := "TxM-013", limitations := #[
      "The pinned Unordered receipt action permits either order of the two key payments."] },
    { id := "TxM-014", limitations := #[
      "The pinned quorum Rotate action permits either order of its unstaked successor and a key payout. Committee, member replacement, and four signatories are fixed."] },
    { id := "TxM-015", limitations := #[
      "The pinned vault Spend family varies the output list of a fixed owner-signed spend. All output orders are permitted."] }]
  statement := { definition := ``OrderPolicy.statement, arguments := #[] }
  components := policyChecks
  theoremPrefix := "orderPolicy"
  fuel := 1000000
  scope := "Check the accepted baseline's output order, then require bounded acceptance of a permitted reversal and explicit rejection of a forbidden reversal. " ++
    "Each reorder branch requires a nonidentity applicability witness. The CEK bound is 1,000,000 steps."
}

end Formal.Universal.Properties.UP015
