import Formal.Universal.Workflow.Executor.Types
import Formal.Universal.Workflow.Types.Check

namespace Formal.Universal.Workflow.Assessor

open Lean

inductive Status where
  | pass | fail | inconclusive
  deriving BEq, Repr

def Status.label : Status → String
  | .pass => "PASS"
  | .fail => "FAIL"
  | .inconclusive => "INCONCLUSIVE"

inductive NotRunReason where
  | notApplicable | unsupported
  deriving BEq, Repr

def NotRunReason.label : NotRunReason → String
  | .notApplicable => "NOT APPLICABLE"
  | .unsupported => "UNSUPPORTED"

structure Row where
  job : CheckJob
  observed : Option Executor.ObservedResult
  status : Status
  issues : Array String
  evidenceComplete : Bool := false
  inapplicable : Bool := false
  /-- The compiler process for this obligation’s module reached the pairing deadline. -/
  timedOut : Bool := false

def Row.label (row : Row) : String :=
  if row.inapplicable then "NOT APPLICABLE" else row.status.label

structure PlanAssessment where
  target : String
  status : Status
  rows : Array Row := #[]
  problems : Array String := #[]
  notes : Array String := #[]
  evidenceDirectory : Option System.FilePath := none
  allBranchesInapplicable : Bool := false
  propertyDefinition : Option PropertyDefinition := none

private def sameIdentity (left right : CheckJob) : Bool :=
  left.name == right.name && left.moduleName == right.moduleName

private def sameMetadata (left right : CheckJob) : Bool :=
  sameIdentity left right && left.propertyId == right.propertyId &&
    left.expected == right.expected && left.statement == right.statement && left.scope == right.scope &&
    left.role == right.role && left.applicability == right.applicability &&
    left.txModelId == right.txModelId && left.binding == right.binding &&
    left.component == right.component && left.optionalBranch == right.optionalBranch &&
    left.branchGroup == right.branchGroup

private def matchesRef (reference : JobRef) (job : CheckJob) : Bool :=
  reference.moduleName == job.moduleName && reference.name == job.name

private structure CheckedObservation where
  row : Row
  trustworthy : Bool

private def observe (execution : Executor.Result)
    (integrityBroken : Bool) (job : CheckJob) : CheckedObservation := Id.run do
  let found := execution.jobs.filter (fun result => sameIdentity result.job job)
  let mut issues : Array String := #[]
  let mut observed := none
  let mut evidenceComplete := false
  if integrityBroken then issues := issues.push "run attribution or generation plan is inconsistent"
  match found.toList with
  | [result] =>
    observed := some result.observed
    evidenceComplete := result.evidenceComplete
    issues := issues ++ result.issues
    unless sameMetadata job result.job do issues := issues.push "job metadata changed during execution"
    unless evidenceComplete do issues := issues.push "execution evidence is incomplete for this obligation"
  | [] => issues := issues.push "missing job observation"
  | _ => issues := issues.push "duplicate job observations"
  if job.role == .applicability then
    unless job.expected == .valid do issues := issues.push "applicability must expect Valid"
    unless job.applicability.isNone do issues := issues.push "applicability obligations cannot require another applicability obligation"
  let trustworthy := issues.isEmpty && evidenceComplete &&
    (observed == some .valid || observed == some .falsified)
  let mut status := Status.inconclusive
  if trustworthy then
    if job.role == .applicability then
      if observed == some .valid then status := .pass
      else issues := issues.push "no applicable scenario in this model"
    else
      status := match observed with
        | some .valid => if job.expected == .valid then .pass else .fail
        | some .falsified => if job.expected == .falsified then .pass else .fail
        | _ => .inconclusive
  else if issues.isEmpty then
    issues := issues.push (if job.role == .applicability then "applicability was not established"
      else "no conclusive property observation")
  let timedOut := execution.modules.any fun m =>
    m.name == job.moduleName && m.process.state == .timedOut
  return { row := { job, observed, status, issues, evidenceComplete, timedOut }, trustworthy }

/-- Qualify properties using their explicit applicability links, then aggregate results. -/
def assessPlan (plan : GenerationPlan) (execution : Executor.Result) : PlanAssessment := Id.run do
  let mut problems := execution.problems
  unless execution.state == .completed do
    problems := problems.push s!"execution did not complete: {reprStr execution.state}"
  if plan.jobs.isEmpty then problems := problems.push "no obligations were executed"
  let mut integrityProblems : Array String := #[]
  if plan.propertyDefinition != execution.propertyDefinition then
    integrityProblems := integrityProblems.push "property definition metadata changed during execution"
  if let .error message := plan.validateBindings then
    integrityProblems := integrityProblems.push s!"invalid model binding: {message}"
  if plan.jobs.isEmpty != (plan.status == .noObligations) then
    integrityProblems := integrityProblems.push "generation status and job count disagree"
  if execution.state == .noObligations && !plan.jobs.isEmpty then
    integrityProblems := integrityProblems.push "execution reports no obligations for a nonempty plan"
  if plan.jobs.any (fun job => (plan.jobs.filter (sameIdentity job)).size != 1) then
    integrityProblems := integrityProblems.push "duplicate requested job"
  if execution.jobs.any (fun result => !plan.jobs.any (sameIdentity result.job)) then
    integrityProblems := integrityProblems.push "execution contains observations for unrequested jobs"
  problems := problems ++ integrityProblems
  let observations := plan.jobs.map (observe execution (!integrityProblems.isEmpty))
  -- Suppress vacuous branch results only after both observations are conclusive.
  -- A falsified branch with an impossible guard is contradictory evidence.
  let unreachableBranches := if !problems.isEmpty || !execution.retentionErrors.isEmpty then #[] else
    observations.filter fun main =>
      main.row.job.optionalBranch && main.trustworthy && main.row.observed == some .valid &&
      observations.any fun support => main.row.job.applicability.any (matchesRef · support.row.job) &&
        support.trustworthy && support.row.observed == some .falsified
  let mut rows := #[]
  for observation in observations do
    let mut row := observation.row
    if unreachableBranches.any (fun main => sameIdentity main.row.job row.job ||
        main.row.job.applicability.any (matchesRef · row.job)) then
      rows := rows.push { row with
        status := .inconclusive, inapplicable := true, issues := #["no applicable scenario in this model"] }
      continue
    if row.job.role == .property then
      if let some reference := row.job.applicability then
        let supports := observations.filter (fun support => matchesRef reference support.row.job)
        let reason := match supports.toList with
          | [support] =>
            if support.row.job.role != .applicability ||
                support.row.job.propertyId != row.job.propertyId then
              some "invalid applicability reference: expected an applicability obligation for this property"
            else if support.row.job.txModelId != row.job.txModelId ||
                support.row.job.binding != row.job.binding || support.row.job.component != row.job.component then
              some "invalid applicability reference: property and support use different model bindings"
            else if support.trustworthy && support.row.observed == some .valid then none
            else if support.trustworthy && support.row.observed == some .falsified then
              if row.job.optionalBranch && observation.trustworthy && row.observed == some .falsified then
                some "falsified property conflicts with proved unreachable branch"
              else some "no applicable scenario in this model"
            else some "applicability was not established"
          | _ => some "invalid applicability reference: missing or ambiguous obligation"
        if let some reason := reason then
          row := { row with status := .inconclusive, issues := row.issues.push reason }
    rows := rows.push row
  let branches := rows.filter (·.job.optionalBranch)
  let allBranchesInapplicable := !branches.isEmpty && branches.all (·.inapplicable) &&
    rows.all (fun row => row.inapplicable || row.status == .pass) && problems.isEmpty
  -- A reachable branch for one action cannot qualify a different action.
  if branches.any (fun row => !row.inapplicable) then
    for group in (branches.toList.map (·.job.branchGroup)).eraseDups do
      let members := branches.filter (·.job.branchGroup == group)
      if members.all (·.inapplicable) then
        problems := problems.push s!"no applicable branch in group {group.getD "default"}"
  let status := if rows.any (·.status == .fail) then Status.fail
    else if !problems.isEmpty || rows.isEmpty || allBranchesInapplicable ||
        rows.any (fun row => row.status == .inconclusive && !row.inapplicable) then .inconclusive
    else .pass
  return { target := plan.targetName, status, rows, problems, allBranchesInapplicable, notes := plan.notes
           evidenceDirectory := execution.directory, propertyDefinition := plan.propertyDefinition }


/-- One assessed combination, with raw logs retained through evidence references. -/
structure CheckResult where
  target : TargetDescription
  check : CheckContext
  status : Status
  reasons : Array String
  obligations : Array Row
  evidence : Array System.FilePath := #[]
  notRun : Option NotRunReason := none
  timedOut : Bool := false
  /-- Named cases excluded by the target before proof generation. -/
  skippedComponents : Array String := #[]

private def expectedText : ExpectedResult → String
  | .valid => "valid"
  | .falsified => "falsified"

private def observedText : Executor.ObservedResult → String
  | .valid => "valid"
  | .falsified => "falsified"
  | .inconclusive => "inconclusive"

private def checkJson (context : CheckContext) : Json :=
  let original := context.binding.combinedCheck.toJson
  let value := match original with
    | .obj _ => original
    | _ => Json.mkObj [("combined_check", original)]
  (value.setObjVal! "property_metadata" context.propertyDefinition.toJson).setObjVal!
    "tx_model_metadata" context.binding.txModel.toJson

/-- Machine-readable check data; final report layout is a separate responsibility. -/
def CheckResult.toJson (result : CheckResult) : Json :=
  let input := do
    let directory ← result.evidence[0]?
    let path := directory / "input.json"
    if result.evidence.contains path then some path else none
  let obligations := result.obligations.map fun row =>
    let obj := Json.mkObj [
      ("module", .str row.job.moduleName), ("name", .str row.job.name),
      ("role", .str row.job.role.label), ("statement", .str row.job.statement),
      ("expected", .str (expectedText row.job.expected)),
      ("observed", row.observed.map (fun value => Json.str (observedText value)) |>.getD .null),
      ("status", .str row.label), ("reasons", Lean.toJson row.issues),
      ("evidenceComplete", .bool row.evidenceComplete),
      ("applicability", row.job.applicability.map (fun reference => Json.mkObj [
        ("module", .str reference.moduleName), ("name", .str reference.name)]) |>.getD .null)]
    let obj := if row.timedOut then obj.setObjVal! "timed_out" (.bool true) else obj
    let obj := match row.job.branchGroup with
      | some group => obj.setObjVal! "branch_group" (.str group)
      | none => obj
    match row.job.component with
    | some name => obj.setObjVal! "component" (.str name)
    | none => obj
  let record := Json.mkObj [
    ("target", Json.mkObj [("name", .str result.target.name),
      ("plutus_version", .str result.target.plutusVersion),
      ("prepared_input", input.map (fun path => Json.str path.toString) |>.getD .null)]),
    ("check", checkJson result.check), ("status", .str result.status.label),
    ("reasons", Lean.toJson result.reasons), ("obligations", .arr obligations),
    ("evidence", Lean.toJson (result.evidence.map (·.toString)))]
  if result.skippedComponents.isEmpty then record
  else record.setObjVal! "skipped_components" (Lean.toJson result.skippedComponents)

/-- Assess one selected combination without interpreting descriptive prose. -/
def assessOne (target : TargetDescription) (context : CheckContext)
    (plan : GenerationPlan) (execution : Executor.Result) : CheckResult := Id.run do
  let assessed := assessPlan plan execution
  let mut status := assessed.status
  let mut reasons := assessed.problems ++ assessed.notes
  let mut obligations := assessed.rows
  let mut notRun := if assessed.allBranchesInapplicable then some NotRunReason.notApplicable else none
  if let .error message := context.validatePlan target plan then
    let reason := s!"invalid selected check: {message}"
    status := .inconclusive
    notRun := none
    reasons := reasons.push reason
    obligations := obligations.map fun row =>
      { row with status := .inconclusive, inapplicable := false, issues := row.issues.push reason }
  for row in obligations do
    for issue in row.issues do
      reasons := reasons.push s!"{row.job.name}: {issue}"
    if row.status == .fail && row.issues.isEmpty then
      let observed := row.observed.map observedText |>.getD "missing"
      reasons := reasons.push
        s!"{row.job.name}: expected {expectedText row.job.expected}, observed {observed}"
  return { target, check := context, status, reasons, obligations, notRun,
           skippedComponents := plan.skippedComponents }

def failure (target : TargetDescription) (context : CheckContext) (message : String) : CheckResult :=
  { target, check := context, status := .inconclusive, reasons := #[message], obligations := #[] }

end Formal.Universal.Workflow.Assessor
