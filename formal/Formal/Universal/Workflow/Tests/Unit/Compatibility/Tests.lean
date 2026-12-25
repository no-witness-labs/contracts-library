import Formal.Universal.Workflow.Preparation.Compatibility
import Formal.Universal.Workflow.Input

namespace Formal.Universal.Workflow.Tests.Unit.Compatibility

open Lean Formal.Universal.Workflow Formal.Universal.TxModels

private def parse (text : String) : Json := (Json.parse text).toOption.getD .null
private def inputs : SpendingInputs := { datum := .constr 0 [.bytes], redeemer := .constr 0 [] }
private def argument (schema : Json) : ArgumentDescription :=
  { schema, title := none, description := none }
private def target (datum : String) (redeemer : String := "{}")
    (definitions : Option Json := none) : TargetDescription := {
  name := "arbitrary.validator"
  plutusVersion := "v3"
  compiledCode := "actual-code-is-not-an-admission-allowlist"
  handlers := #[{ name := "renamed.spend", purpose := some .spend, datum := some (argument (parse datum)), redeemer := some (argument (parse redeemer)), declaredHash := none }]
  parameters := none
  definitions
  compiler := none }
private def datum : String :=
  "{\"dataType\":\"constructor\",\"index\":0,\"fields\":[{\"dataType\":\"bytes\"}]}"
private def nullary : String :=
  "{\"dataType\":\"constructor\",\"index\":0,\"fields\":[]}"

private def assertAdmission (label : String) (value : TargetDescription) (expected : Bool) : IO Unit := do
  let result := Preparation.Compatibility.check value inputs
  unless result.isOk == expected do
    throw (IO.userError s!"FAIL: {label}: {repr result}")

private def checkTags : IO Unit := do
  let tags := Preparation.Compatibility.fieldlessSpendTags
  let direct := target datum nullary
  let sparse := "{\"anyOf\":[{\"title\":\"renamed\",\"dataType\":\"constructor\",\"index\":17,\"fields\":[]},"
    ++ "{\"$ref\":\"#/definitions/雪~1~0\"}]}"
  let defs := parse ("{\"雪/~\":" ++ nullary ++ ",\"alias\":" ++ sparse ++ "}")
  let declared := target datum "{\"$ref\":\"#/definitions/alias\"}" (some defs)
  unless tags direct == #[0] && tags declared == #[17, 0] &&
      tags { declared with name := "changed", definitions := some (parse (defs.compress.replace "renamed" "ignored")) }
        == #[17, 0] do
    throw (IO.userError "FAIL: fieldless redeemer hints depend on annotations or lose declared tags")
  assertAdmission "multiple witness hints do not broaden admission" declared false
  for bad in ["{}", "null", "{\"anyOf\":[]}", "{\"anyOf\":{}}", "{\"dataType\":\"bytes\"}",
      "{\"anyOf\":[" ++ nullary ++ ",{}]}",
      "{\"anyOf\":[" ++ nullary ++ "," ++ datum ++ "]}",
      "{\"anyOf\":[" ++ nullary ++ ",{\"$ref\":\"#/definitions/雪~1~0\"}]}",
      "{\"$ref\":\"#/definitions/alias\",\"minLength\":0}",
      "{\"$ref\":\"#/definitions/missing\"}", "{\"$ref\":\"#/definitions/a~2b\"}",
      nullary.replace ":0" ":-1", nullary.replace ":0" ":0.5", nullary.replace "[]" "{}"] do
    unless (tags (target datum bad (some defs))).isEmpty do
      throw (IO.userError s!"FAIL: unexpected redeemer hints for {bad}")
  let cycle := target datum "{\"$ref\":\"#/definitions/a\"}"
    (some (parse "{\"a\":{\"anyOf\":[{\"$ref\":\"#/definitions/a\"}]}}"))
  for ambiguous in [cycle, { direct with handlers := #[] },
      { direct with handlers := direct.handlers ++ direct.handlers },
      { direct with handlers := direct.handlers.map fun h => { h with redeemer := none } }] do
    unless (tags ambiguous).isEmpty do throw (IO.userError "FAIL: ambiguous redeemer hints")

private def checkRecords : IO Unit := do
  let hints := Preparation.Compatibility.SimpleRecord.hints
  let int := Json.mkObj [("dataType", .str "integer")]
  let bytes := Json.mkObj [("dataType", .str "bytes")]
  let list := Json.mkObj [("dataType", .str "list"), ("items", bytes)]
  let field := Json.mkObj [("$ref", .str "#/definitions/field")]
  let record := fun fields => Json.mkObj [("dataType", .str "constructor"),
    ("index", toJson 6), ("fields", Json.arr fields)]
  let base := target "{}" "{}" (some (Json.mkObj [("field", int)]))
  let exampleTarget := fun data action => {base with handlers := base.handlers.map fun h =>
    {h with datum := some (argument data), redeemer := some (argument action)}}
  let numeric := exampleTarget (record #[field, int, int]) int
  let mixed := exampleTarget (record #[bytes, list, int]) (parse nullary)
  unless hints numeric == #[6, 3, 2, 2, 2] && hints mixed == #[6, 3, 0, 1, 2, 0] &&
      hints {mixed with name := "renamed", compiledCode := ""} == hints mixed do
    throw (IO.userError "FAIL: numeric or mixed record lost its declared shape")
  for unknown in [exampleTarget (record #[]) int, exampleTarget (record #[int,int,int,int]) int,
      exampleTarget (record #[Json.null]) int, exampleTarget (record #[int]) bytes,
      {numeric with definitions := some (Json.mkObj [("field", field)])}] do
    unless (hints unknown).isEmpty do throw (IO.userError "FAIL: unsupported record produced hints")

def run : IO Unit := do
  checkTags
  checkRecords
  let original ← IO.FS.readFile "Formal/Universal/Workflow/Tests/UP001/Inputs/plutus.json"
  for selector in ["vault.vault", "vault_buggy.vault_buggy"] do
    match Formal.Universal.Workflow.Input.parse original selector with
    | .error error => throw (IO.userError s!"FAIL: original fixture: {error}")
    | .ok result => assertAdmission "original UP001 target" result.target true
  assertAdmission "typed inputs" (target datum nullary) true
  assertAdmission "untyped redeemer" (target datum) true
  assertAdmission "untyped datum" (target "{}" nullary) true
  assertAdmission "annotations have no roles"
    (target "{\"title\":\"unrelated\",\"description\":\"changed\",\"$comment\":\"any data\"}") true
  assertAdmission "singleton union"
    (target ("{\"anyOf\":[" ++ datum ++ "]}") nullary) true
  for bad in ["null", "[]", "{\"dataType\":\"bytes\"}",
      "{\"dataType\":\"constructor\",\"index\":0.5,\"fields\":[{}]}",
      "{\"dataType\":\"constructor\",\"index\":-1,\"fields\":[{}]}",
      "{\"dataType\":\"constructor\",\"index\":1,\"fields\":[{}]}",
      "{\"dataType\":\"constructor\",\"index\":0,\"fields\":[]}",
      "{\"dataType\":\"constructor\",\"index\":0,\"fields\":{}}",
      "{\"dataType\":\"constructor\",\"index\":0,\"fields\":[{\"dataType\":\"integer\"}]}",
      "{\"minLength\":0}", "{\"maxLength\":100}", "{\"enum\":[]}",
      "{\"anyOf\":[]}", "{\"anyOf\":[{},{}]}",
      "{\"$ref\":\"https://example.test/schema\"}",
      "{\"$ref\":\"#/definitions/missing\"}",
      "{\"$ref\":\"#/definitions/a~2b\"}"] do
    assertAdmission "unsupported or mismatched schema" (target bad) false
  let definitions := parse ("{\"雪/~\":" ++ datum ++ ",\"alias\":{\"$ref\":\"#/definitions/雪~1~0\"}}")
  assertAdmission "unicode escaped local pointer and alias"
    (target "{\"$ref\":\"#/definitions/alias\"}" nullary (some definitions)) true
  assertAdmission "ref with annotations"
    (target "{\"$ref\":\"#/definitions/alias\",\"title\":\"changed\"}" nullary
      (some definitions)) true
  assertAdmission "ref sibling constraint"
    (target "{\"$ref\":\"#/definitions/alias\",\"minLength\":0}" nullary
      (some definitions)) false
  assertAdmission "nested path"
    (target "{\"$ref\":\"#/definitions/outer/inner\"}" nullary
      (some (parse ("{\"outer\":{\"inner\":" ++ datum ++ "}}")))) true
  assertAdmission "cycle"
    (target "{\"$ref\":\"#/definitions/a\"}" nullary
      (some (parse "{\"a\":{\"$ref\":\"#/definitions/b\"},\"b\":{\"$ref\":\"#/definitions/a\"}}"))) false
  let percentDefinitions := parse "{\"a\":{\"dataType\":\"integer\"},\"%61\":{},\"%2F\":{},\"%25\":{}}"
  for ref in ["#/definitions/%61", "#/definitions/%2F", "#/definitions/%25"] do
    let schema := Json.mkObj [("$ref", Json.str ref)]
    let candidate := target schema.compress nullary (some percentDefinitions)
    assertAdmission "percent reference cannot select a masking literal key" candidate false
    match Preparation.Compatibility.check candidate inputs with
    | .error message =>
      unless message == "percent-encoded URI fragments are unsupported" do
        throw (IO.userError s!"FAIL: percent reference explanation: {message}")
    | .ok _ => throw (IO.userError "FAIL: percent reference was admitted")
  let mut deep := parse datum
  for _ in List.range 130 do
    deep := Json.mkObj [("anyOf", Json.arr #[deep])]
  assertAdmission "finite nesting bound" (target deep.compress nullary) false
  assertAdmission "typed bytes constraint"
    (target "{\"dataType\":\"constructor\",\"index\":0,\"fields\":[{\"dataType\":\"bytes\",\"maxLength\":32}]}" nullary) false
  assertAdmission "malformed union" (target "{\"anyOf\":{}}" nullary) false
  assertAdmission "missing nested reference path"
    (target "{\"$ref\":\"#/definitions/outer/missing\"}" nullary
      (some (parse "{\"outer\":{}}"))) false
  let base := target datum nullary
  assertAdmission "version" { base with plutusVersion := "v2" } false
  assertAdmission "empty explicit parameters" { base with parameters := some #[] } true
  assertAdmission "parameterized" { base with parameters := some #[argument (parse "{}")] } false
  assertAdmission "missing spend" { base with handlers := #[] } false
  assertAdmission "duplicate spend" { base with handlers := base.handlers ++ base.handlers } false
  assertAdmission "missing datum"
    { base with handlers := base.handlers.map fun h => { h with datum := none } } false
  assertAdmission "missing redeemer"
    { base with handlers := base.handlers.map fun h => { h with redeemer := none } } false
  assertAdmission "other purposes harmless"
    { base with handlers := base.handlers.push { name := "mint", purpose := some .mint, datum := none, redeemer := none, declaredHash := none } } true

end Formal.Universal.Workflow.Tests.Unit.Compatibility
