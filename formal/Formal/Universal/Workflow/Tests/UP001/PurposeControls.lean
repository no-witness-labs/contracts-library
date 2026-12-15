import Lean.Data.Json
import Formal.Universal.Workflow.Tests.Support

namespace Formal.Universal.Workflow.Tests.UP001.PurposeControls

open Lean System
open Formal.Universal.Workflow.Tests.Support (check rows stringField)

private def purposes := #["spend", "mint", "withdraw", "publish", "vote", "propose"]

private def readJson (p : FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile p))

private def checkTarget (root : FilePath) (v : Json) : IO Unit := do
  let name ← stringField v "name"
  let (declared, acceptingPurpose) ← match name with
    | "all_declared.all_declared" => pure (purposes, none)
    | "fallback_only.fallback_only" => pure (#[], some "propose")
    | "purpose_mix.purpose_mix" => pure (#["mint", "withdraw"], some "spend")
    | _ => throw (IO.userError s!"unexpected control {name}")
  let eligible := purposes.filter (!declared.contains ·)
  let #[entry] ← rows v | throw (IO.userError s!"{name}: expected a single UP-001 model result")
  check s!"{name}: merged binding finished within the wall limit"
    ((← stringField entry "tx_model") == "TxM-017" &&
     (entry.getObjVal? "property" >>= fun id => id.getObjValAs? String "id").toOption == some "UP-001" &&
     (entry.getObjValAs? Bool "timed_out").toOption == some false && (entry.getObjVal? "error").toOption == some .null)
  let path := root / (← stringField entry "result")
  let result ← readJson path
  let exclusions := (result.getObjValAs? (Array String) "skipped_components").toOption.getD #[]
  let jobs ← IO.ofExcept (result.getObjVal? "obligations" >>= Json.getArr?)
  check s!"{name}: record the exact declared exclusions and undeclared components"
    (exclusions == declared && (← jobs.mapM (fun j => stringField j "component")) == eligible)
  let some dir := path.parent | throw (IO.userError s!"{name}: missing check directory")
  if eligible.isEmpty then
    check s!"{name}: no eligible purpose cannot count as a passing check"
      ((entry.getObjValAs? String "not_run").toOption == some "not_applicable" &&
       (← stringField result "status") == "INCONCLUSIVE" && !(← (dir / "execution.json").pathExists))
  else
    let execution ← readJson (dir / "execution.json")
    check s!"{name}: the accepted undeclared purpose falsifies the conjunction"
      ((entry.getObjVal? "not_run").toOption == some .null &&
       (← stringField result "status") == "FAIL" &&
       (execution.getObjValAs? String "state").toOption == some "completed" &&
       (execution.getObjValAs? Nat "budgetMs").toOption == some 300000)
    for (job, purpose) in jobs.zip eligible do
      let violates := acceptingPurpose == some purpose
      check s!"{name}: {purpose} has its own complete bounded nonacceptance observation"
        ((← stringField job "role") == "property" &&
         (job.getObjValAs? Bool "evidenceComplete").toOption == some true &&
         (← stringField job "statement") == s!"Formal.Universal.Properties.UP001.statement (accepts 5000000) (ctx .{purpose})" &&
         (← stringField job "observed") == (if violates then "falsified" else "valid") &&
         (← stringField job "status") == (if violates then "FAIL" else "PASS"))

/-- Verify completed public workflow results against the three frozen Aiken controls. -/
def readback (runDir : FilePath) : IO Unit := do
  let blueprint := "Formal/Universal/Workflow/Tests/UP001/Controls/plutus.json"
  let index ← readJson (runDir / "run.json")
  check "run finished on the frozen purpose controls"
    ((index.getObjValAs? Bool "finished").toOption == some true &&
     (index.getObjValAs? (Array String) "errors").toOption == some #[] &&
     (← readJson (runDir / "input.json")) == (← readJson blueprint))
  let validators ← IO.ofExcept (index.getObjVal? "validators" >>= Json.getArr?)
  let names ← validators.mapM fun v => stringField v "name"
  check "the run includes every independent declaration control"
    (names.size == 3 && names.toList.eraseDups.length == 3)
  validators.forM (checkTarget runDir)
  IO.println "UP-001 purpose controls passed: two mixed FAIL results and one all-declared SKIPPED."

end Formal.Universal.Workflow.Tests.UP001.PurposeControls
