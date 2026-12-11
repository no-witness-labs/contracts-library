import Formal.Universal.Properties.UP013.Run
import Formal.Universal.TxModels.Definitions.TxM007
import Formal.Universal.TxModels.Definitions.TxM008
import Formal.Universal.TxModels.Definitions.TxM016
import Formal.Universal.Workflow.Declarative.Catalogue
import Formal.Universal.Workflow.Input

namespace Formal.Universal.Workflow.Tests.UP013.Fixture

open Formal.Universal.Workflow Formal.Universal.Workflow.Declarative

def blueprint := "Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json"

def selector := "linear_vesting.linear_vesting"

def vesting : Array CheckId := #[
  { propertyId := "UP-013", definitionVersion := 1, modelId := "TxM-007" },
  { propertyId := "UP-013", definitionVersion := 1, modelId := "TxM-008" }]

def shared : CheckId := { propertyId := "UP-013", definitionVersion := 1, modelId := "TxM-016" }

def selection := vesting.push shared

def property : Property := {
    run := Formal.Universal.Properties.UP013.run
    runModule := "Formal.Universal.Properties.UP013.Run"
    definitionModule := "Formal.Universal.Properties.UP013.Definition"
    metadataPath := "Formal/Universal/Properties/UP013/metadata.json" }

def catalogue : IO Catalogue := do
  IO.ofExcept (← Catalogue.load #[property] #[
    { moduleName := "Formal.Universal.TxModels.Definitions.TxM007"
      runnable := Formal.Universal.TxModels.TxM007.runnable },
    { moduleName := "Formal.Universal.TxModels.Definitions.TxM008"
      runnable := Formal.Universal.TxModels.TxM008.runnable },
    { moduleName := "Formal.Universal.TxModels.Definitions.TxM016"
      runnable := Formal.Universal.TxModels.TxM016.runnable }])

def input : IO InputResult := do
  IO.ofExcept ((← Input.read blueprint selector).mapError toString)

end Formal.Universal.Workflow.Tests.UP013.Fixture
