import Formal.Universal.Properties.UP013.Run
import Formal.Universal.TxModels.Definitions.TxM018
import Formal.Universal.Workflow.Declarative.Catalogue
import Formal.Universal.Workflow.Input

namespace Formal.Universal.Workflow.Tests.UP013.Fixture

open Formal.Universal.Workflow Formal.Universal.Workflow.Declarative

def blueprint := "Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json"

def selector := "linear_vesting.linear_vesting"

def merged : CheckId := { propertyId := "UP-013", definitionVersion := 1, modelId := "TxM-018" }

def selection := #[merged]

def model : Model := {
    moduleName := "Formal.Universal.TxModels.Definitions.TxM018"
    runnable := Formal.Universal.TxModels.TxM018.runnable }

def property : Property := {
    run := Formal.Universal.Properties.UP013.run
    runModule := "Formal.Universal.Properties.UP013.Run"
    definitionModule := "Formal.Universal.Properties.UP013.Definition"
    metadataPath := "Formal/Universal/Properties/UP013/metadata.json" }

def catalogue : IO Catalogue := do
  IO.ofExcept (← Catalogue.load #[property] #[model])

def input : IO InputResult := do
  IO.ofExcept ((← Input.read blueprint selector).mapError toString)

end Formal.Universal.Workflow.Tests.UP013.Fixture
