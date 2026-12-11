import Formal.Universal.Workflow.Assessor

namespace Formal.Universal.Workflow.App

open Lean

/-- Encode a logical name as one filesystem component without losing identity. -/
def safeName (name : String) : String :=
  String.join (name.toUTF8.toList.map fun byte =>
    let value := byte.toNat
    let ordinary := (value >= 48 && value <= 57) || (value >= 65 && value <= 90) ||
      (value >= 97 && value <= 122) || value == 45 || value == 95 ||
      (value == 46 && name != "." && name != "..")
    if ordinary then (Char.ofNat value).toString
    else
      let hex := "0123456789ABCDEF".toList.toArray
      "%" ++ (hex[value / 16]!).toString ++ (hex[value % 16]!).toString)

def checkFolder (id : CheckId) : String :=
  s!"{safeName id.propertyId}-v{id.definitionVersion}-{safeName id.modelId}"

def checkDirectory (name : String) (id : CheckId) : System.FilePath :=
  System.FilePath.mk "validators" / safeName name / checkFolder id

structure CheckRun where
  id : CheckId
  resultFile : Option System.FilePath := none
  error : Option String := none
  result : Option Assessor.CheckResult := none
  deriving Inhabited

structure ValidatorRun where
  name : String
  preparationError : Option String := none
  checks : Array CheckRun := #[]
  deriving Inhabited

structure RunRecord where
  directory : System.FilePath
  input : Option System.FilePath := none
  sourceIndex : Option System.FilePath := none
  options : Json := .null
  validators : Array ValidatorRun := #[]
  finished : Bool := false
  errors : Array String := #[]
  elapsedMs : Nat := 0

/-- Non-execution applies only to inconclusive results without operational errors. -/
def CheckRun.notRunReason (check : CheckRun) : Option Assessor.NotRunReason := do
  if check.error.isSome then none else do
    let result ← check.result
    if result.status == .inconclusive then result.notRun else none

/-- Timeout display requires an inconclusive execution without a skip or operational error. -/
def CheckRun.timedOut (check : CheckRun) : Bool :=
  check.error.isNone && check.result.any (fun result =>
    result.status == .inconclusive && result.notRun.isNone && result.timedOut)

def CheckRun.displayStatus (check : CheckRun) : String :=
  if check.error.isSome then "ERROR" else
    match check.result with
    | none => "ERROR"
    | some result => match result.status with
      | .pass => "PASS"
      | .fail => "FAIL"
      | .inconclusive =>
        if check.notRunReason.isSome then "SKIPPED"
        else if check.timedOut then "TIMEOUT" else "ERROR"

/-- Model title from the binding retained with this check's assessment. -/
def CheckRun.modelTitle? (check : CheckRun) : Option String := do
  let result ← check.result
  let title ← (result.check.binding.txModel.toJson.getObjValAs? String "title").toOption
  if title.trim.isEmpty then none else some title

/-- The assessor has already qualified each property component with its own support. -/
def CheckRun.componentVerdicts (check : CheckRun) : Array (String × String) := Id.run do
  let some result := check.result | return #[]
  let executed := result.obligations.filterMap fun row => do
    guard (row.job.role == .property)
    let name ← row.job.component
    let label := if row.status == .inconclusive && !row.inapplicable then
      if row.timedOut then "TIMEOUT" else "UNRESOLVED"
      else row.label
    return (name, label)
  return executed ++ result.skippedComponents.map (fun name => (name, "SKIPPED"))

def CheckRun.toJson (check : CheckRun) : Json := Json.mkObj [
  ("property", Json.mkObj [("id", .str check.id.propertyId),
    ("definition_version", Lean.toJson check.id.definitionVersion)]),
  ("tx_model", .str check.id.modelId),
  ("result", check.resultFile.map (fun path => Json.str path.toString) |>.getD .null),
  ("error", check.error.map Json.str |>.getD .null),
  ("timed_out", .bool check.timedOut),
  ("not_run", match check.notRunReason with
    | some .notApplicable => .str "not_applicable"
    | some .unsupported => .str "unsupported"
    | none => .null)]

def ValidatorRun.toJson (validator : ValidatorRun) : Json := Json.mkObj [
  ("name", .str validator.name),
  ("preparation_error", validator.preparationError.map Json.str |>.getD .null),
  ("checks", .arr (validator.checks.map fun check =>
    let encoded := check.toJson
    if validator.preparationError.isSome then
      (encoded.setObjVal! "not_run" .null).setObjVal! "timed_out" (.bool false)
    else encoded))]

def RunRecord.toJson (run : RunRecord) : Json := Json.mkObj [
  ("input", run.input.map (fun path => Json.str path.toString) |>.getD .null),
  ("source_index", run.sourceIndex.map (fun path => Json.str path.toString) |>.getD .null),
  ("options", run.options), ("validators", .arr (run.validators.map ValidatorRun.toJson)),
  ("finished", .bool run.finished), ("errors", Lean.toJson run.errors),
  ("elapsed_ms", Lean.toJson run.elapsedMs)]

def writeText (path : System.FilePath) (contents : String) : IO Unit := do
  let handle ← IO.FS.Handle.mk path .write
  handle.putStr contents
  handle.flush

def RunRecord.save (run : RunRecord) : IO Unit := do
  let temporary := run.directory / "run.json.tmp"
  writeText temporary (run.toJson.pretty ++ "\n")
  IO.FS.rename temporary (run.directory / "run.json")

/-- Exit codes describe app completion and retention; check verdicts remain data. -/
def RunRecord.exitCode (run : RunRecord) : UInt32 :=
  if !run.finished || !run.errors.isEmpty || run.validators.any (fun validator =>
      validator.preparationError.isSome || validator.checks.any (·.error.isSome)) then 2 else 0

private def terminalText (text : String) : String :=
  String.join (text.toList.map fun character =>
    if character == '\n' then "\\n"
    else if character == '\r' then "\\r"
    else if character == '\t' then "\\t"
    else if character.toNat < 32 || character.toNat == 127 then
      "<" ++ toString character.toNat ++ ">"
    else character.toString)

private def padRight (text : String) (width : Nat) : String :=
  text ++ String.mk (List.replicate (width - text.length) ' ')

private def padLeft (text : String) (width : Nat) : String :=
  String.mk (List.replicate (width - text.length) ' ') ++ text

private def modelDetails (validator : ValidatorRun) : Array String × Array String := Id.run do
  if validator.preparationError.isSome then return (#[], #[])
  let executed := validator.checks.filter (fun c => c.result.any (fun r =>
    !r.obligations.isEmpty || !r.skippedComponents.isEmpty))
  let key := fun (c : CheckRun) => (c.id.propertyId, c.id.definitionVersion)
  let mut mixed := #[]
  let mut components := #[]
  for property in (executed.map key).toList.eraseDups do
    let group := executed.filter (fun c => key c == property)
    let hasComponents := group.any (fun c => !c.componentVerdicts.isEmpty)
    let hasMixed := group.any (fun c => c.displayStatus == "PASS") &&
      group.any (fun c => c.displayStatus == "FAIL")
    unless hasComponents || hasMixed do continue
    let mut lines := #[s!"{terminalText validator.name} / {terminalText property.1} v{property.2}"]
    for check in group do
      let title := (check.modelTitle?.map (fun t => "  " ++ terminalText t)).getD ""
      lines := lines.push s!"  {terminalText check.id.modelId}{title}  {check.displayStatus}"
      for (name, verdict) in check.componentVerdicts do
        lines := lines.push s!"    {terminalText name}  {verdict}"
    if hasComponents then components := components ++ lines else mixed := mixed ++ lines
  return (mixed, components)

def RunRecord.text (run : RunRecord) : String := Id.run do
  let labels := run.validators.map fun validator =>
    let label := terminalText validator.name
    if label.length > 56 then label.take 53 ++ "..." else label
  let width := labels.foldl (fun width name => max width name.length) 9
  let mut lines := #["Plutus UPV", "",
    s!"{padRight "Validator" width}  {padLeft "PASS" 5}  {padLeft "FAIL" 5}  {padLeft "SKIPPED" 7}  {padLeft "ERROR" 5}  {padLeft "TIMEOUT" 7}",
    String.mk (List.replicate (width + 39) '-')]
  let mut total := 0
  let mut recorded := 0
  for index in [:run.validators.size] do
    let validator := run.validators[index]!
    let count := fun status => (validator.checks.filter fun check =>
      (if validator.preparationError.isSome then "ERROR" else check.displayStatus) == status).size
    lines := lines.push s!"{padRight labels[index]! width}  {padLeft (toString (count "PASS")) 5}  {padLeft (toString (count "FAIL")) 5}  {padLeft (toString (count "SKIPPED")) 7}  {padLeft (toString (count "ERROR")) 5}  {padLeft (toString (count "TIMEOUT")) 7}"
    total := total + validator.checks.size
    recorded := recorded + (validator.checks.filter (·.resultFile.isSome)).size
  lines := lines ++ #["",
    "Key:",
    "  PASS: met the check expectations within its model, assumptions, and bounds.",
    "  FAIL: did not meet the check expectations; inspect the recorded result.",
    "  SKIPPED: not applicable or unsupported for this validator/model combination.",
    "  ERROR: no reliable result for another reason; see the recorded details.",
    "  TIMEOUT: verification exceeded its execution time limit."]
  let details := run.validators.map modelDetails
  let mixed := details.flatMap Prod.fst
  let components := details.flatMap Prod.snd
  if !mixed.isEmpty then lines := lines ++ #["", "Mixed verdicts by model"] ++ mixed
  if !components.isEmpty then lines := lines ++ #["", "Verdicts by component"] ++ components
  lines := lines ++ #["", s!"Recorded checks: {recorded}/{total}", s!"Elapsed: {run.elapsedMs} ms"]
  if total == 0 && run.errors.isEmpty then
    lines := lines.push "No checks selected; verification was not run."
  for validator in run.validators do
    if let some message := validator.preparationError then
      lines := lines.push s!"Preparation error ({terminalText validator.name}): {terminalText message}"
    for check in validator.checks do
      if let some message := check.error then
        lines := lines.push s!"Error ({terminalText validator.name}, {terminalText check.id.propertyId}, {terminalText check.id.modelId}): {terminalText message}"
  for message in run.errors do lines := lines.push s!"Error: {terminalText message}"
  if !run.finished then lines := lines.push "Run did not finish; inspect the saved index and files."
  lines := lines ++ #[s!"Output: {run.directory}", s!"Review: {run.directory / "README.md"}",
    s!"Index: {run.directory / "run.json"}"]
  return String.intercalate "\n" lines.toList ++ "\n"

end Formal.Universal.Workflow.App
