import Formal.Universal.Properties.UP000.Run
import Formal.Universal.TxModels.Definitions.TxM016
import Formal.Universal.Workflow.Declarative.Catalogue
import Formal.Universal.Workflow.Input

namespace Formal.Universal.Workflow.Tests.UP000.Fixture

open Formal.Universal.Workflow Formal.Universal.Workflow.Declarative

def blueprint := "Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json"

def selector := "linear_vesting.linear_vesting"

def id : CheckId := { propertyId := "UP-000", definitionVersion := 1, modelId := "TxM-016" }

def selection := #[id]

def expectedStatement := "Formal.Universal.Properties.UP000.statement validScriptContext (accepts 1000000) spend"

def model : Model := {
  moduleName := "Formal.Universal.TxModels.Definitions.TxM016"
  runnable := Formal.Universal.TxModels.TxM016.runnable }

def catalogue : IO Catalogue := do
  IO.ofExcept (← Catalogue.load #[{
    run := Formal.Universal.Properties.UP000.run
    runModule := "Formal.Universal.Properties.UP000.Run"
    definitionModule := "Formal.Universal.Properties.UP000.Definition"
    metadataPath := "Formal/Universal/Properties/UP000/metadata.json" }] #[model])

end Formal.Universal.Workflow.Tests.UP000.Fixture
