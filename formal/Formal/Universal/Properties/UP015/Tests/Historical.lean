import Formal.Universal.Properties.UP015.Run
import Formal.Universal.TxModels.Definitions.TxM007
import Formal.Universal.TxModels.Definitions.TxM012
import Formal.Universal.TxModels.Definitions.TxM013
import Formal.Universal.TxModels.Definitions.TxM014
import Formal.Universal.TxModels.Definitions.TxM015

/-! The five pre-merge v2 bindings at bc72edc, for historical plan comparison
and the original test-only policy controls. Discovery reads the public Run.lean. -/

namespace Formal.Universal.Properties.UP015.Tests.Historical

open Formal.Universal.Workflow Formal.Universal.Workflow.Declarative

def models : Array Model := #[
  ⟨"Formal.Universal.TxModels.Definitions.TxM007", TxModels.TxM007.runnable⟩,
  ⟨"Formal.Universal.TxModels.Definitions.TxM012", TxModels.TxM012.runnable⟩,
  ⟨"Formal.Universal.TxModels.Definitions.TxM013", TxModels.TxM013.runnable⟩,
  ⟨"Formal.Universal.TxModels.Definitions.TxM014", TxModels.TxM014.runnable⟩,
  ⟨"Formal.Universal.TxModels.Definitions.TxM015", TxModels.TxM015.runnable⟩]

def id : CheckId := { propertyId := "UP-015", definitionVersion := 2, modelId := "TxM-007" }

private def historicalChecks (model : Model) : Array Component :=
  let ns := model.runnable.context.getPrefix
  let candidate := if model.runnable.metadata.id == "TxM-015" then
    some (ns.str "orderWitness").toString else none
  UP015.policyChecks (ns.str "outputOrderAllowed").toString candidate

def run : PropertyRun := {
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
  components := historicalChecks
  theoremPrefix := "orderPolicy"
  fuel := 1000000
  scope := "Check the accepted baseline's output order, then require bounded acceptance of a permitted reversal and explicit rejection of a forbidden reversal. " ++
    "Each reorder branch requires a nonidentity applicability witness. The CEK bound is 1,000,000 steps."
}

def property : Property := {
  run
  runModule := "Formal.Universal.Properties.UP015.Run"
  definitionModule := "Formal.Universal.Properties.UP015.Definition"
  metadataPath := "Formal/Universal/Properties/UP015/metadata.json" }

end Formal.Universal.Properties.UP015.Tests.Historical
