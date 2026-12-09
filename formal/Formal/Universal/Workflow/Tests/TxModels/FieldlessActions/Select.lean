import Formal.Universal.Workflow.Preparation.Compatibility
import Formal.Universal.TxModels.Definitions.TxM009

namespace Formal.Universal.Workflow.Tests.TxModels.FieldlessActions

open Formal.Universal.TxModels

open Lean Formal.Universal.Workflow
open Formal.Universal.Workflow.Preparation

/-- Only an explicitly declared fieldless constructor can supply an action in this experiment. -/
structure Action where
  name : String
  tag : Nat
  fields : Nat
  schema : Json

private def checkKeys (schema : Json) (allowed : List String) : Except String Unit := do
  for (key, _) in (← schema.getObj?).toList do
    unless (["title", "description", "$comment"] ++ allowed).contains key do
      throw s!"unsupported schema keyword '{key}'"

private def dereference (defs : Option Json) (schema : Json) (fuel : Nat := 128)
    (seen : List String := []) : Except String Json := do
  let .ok value := schema.getObjVal? "$ref" | return schema
  checkKeys schema ["$ref"]
  let ref ← value.getStr?
  if seen.contains ref then throw "cyclic action schema"
  let remaining + 1 := fuel | throw "action schema depth limit exceeded"
  dereference defs (← Compatibility.resolveLocalRef defs ref) remaining (ref :: seen)

def declaredActions (defs : Option Json) (root : Json) : Except String (Array Action) := do
  let root ← dereference defs root
  let branches ← match root.getObjVal? "anyOf" with
    | .ok union => do
      checkKeys root ["anyOf"]
      union.getArr?
    | .error _ => pure #[root]
  if branches.isEmpty then throw "empty action union"
  let mut actions : Array Action := #[]
  for branch in branches do
    let schema ← dereference defs branch
    checkKeys schema ["dataType", "index", "fields"]
    unless (← schema.getObjValAs? String "dataType") == "constructor" do
      throw "expected declared constructor actions"
    let name ← schema.getObjValAs? String "title"
    let tag ← schema.getObjValAs? Nat "index"
    let fields ← (← schema.getObjVal? "fields").getArr?
    if name.isEmpty || actions.any (fun a => a.name == name || a.tag == tag) then
      throw "empty action name or ambiguous action declaration"
    actions := actions.push ⟨name, tag, fields.size, schema⟩
  return actions

def select (target : TargetDescription) (name : String) (datum : DataShape := TxM009.inputs.datum) :
    Except String Nat := do
  let [spend] := (target.handlers.filter (·.purpose == some .spend)).toList
    | throw "expected one spending handler"
  let some red := spend.redeemer | throw "missing spending redeemer"
  let actions ← declaredActions target.definitions red.schema
  let some action := actions.find? (·.name == name) | throw s!"undeclared action '{name}'"
  if action.fields != 0 then throw s!"action '{name}' requires {action.fields} field(s)"
  let handlers := target.handlers.map fun h =>
    if h.purpose == some .spend then { h with redeemer := some { red with schema := action.schema } } else h
  Compatibility.check { target with handlers } { datum, redeemer := .constr action.tag [] }
  return action.tag

end Formal.Universal.Workflow.Tests.TxModels.FieldlessActions
