import Formal.Universal.Properties.UP004.Run
import Formal.Universal.TxModels.Definitions.TxM016
import Formal.Universal.Workflow.Declarative.Catalogue
import Formal.Universal.Workflow.Input

namespace Formal.Universal.Workflow.Tests.UP004.Fixture

open Formal.Universal.Workflow Formal.Universal.Workflow.Declarative

def blueprint := "Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json"

def selector := "linear_vesting.linear_vesting"

def id : CheckId := { propertyId := "UP-004", definitionVersion := 1, modelId := "TxM-016" }

def selection := #[id]

def expectedStatement := "Formal.Universal.Properties.UP004.statement validScriptContext (rejects 1000000) spend"

def model : Model := {
  moduleName := "Formal.Universal.TxModels.Definitions.TxM016"
  runnable := Formal.Universal.TxModels.TxM016.runnable }

def catalogue : IO Catalogue := do
  IO.ofExcept (← Catalogue.load #[{
    run := Formal.Universal.Properties.UP004.run
    runModule := "Formal.Universal.Properties.UP004.Run"
    definitionModule := "Formal.Universal.Properties.UP004.Definition"
    metadataPath := "Formal/Universal/Properties/UP004/metadata.json" }] #[model])

end Formal.Universal.Workflow.Tests.UP004.Fixture
