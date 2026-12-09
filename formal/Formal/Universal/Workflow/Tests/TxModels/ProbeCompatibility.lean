import Formal.Universal.TxModels.Definitions.TxM009
import Formal.Universal.Workflow.Input
import Formal.Universal.Workflow.Preparation.Compatibility

open Formal.Universal.Workflow
open Formal.Universal.TxModels

/-- Report the current shared admission policy of TxM-009, TxM-010 and TxM-011. -/
def main (paths : List String) : IO Unit := do
  if paths.isEmpty then
    throw (IO.userError "Supply at least one blueprint path.")
  for path in paths do
    IO.println path
    let source ← IO.FS.readFile path
    match Input.discover source with
    | .error error => IO.println s!"  intake: {error}"
    | .ok names =>
      for name in names do
        match Input.parse source name with
        | .error error => IO.println s!"  {name}: intake: {error}"
        | .ok input =>
          match Preparation.Compatibility.check input.target TxM009.inputs with
          | .ok () => IO.println s!"  {name}: admitted"
          | .error reason => IO.println s!"  {name}: {reason}"
