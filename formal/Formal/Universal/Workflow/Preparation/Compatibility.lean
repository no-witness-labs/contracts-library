import Formal.Universal.Workflow.Types.Target
import Formal.Universal.TxModels.Requirements

namespace Formal.Universal.Workflow.Preparation.Compatibility

open Lean Formal.Universal.TxModels

private def required (value : Option α) (message : String) : Except String α :=
  match value with
  | some value => .ok value
  | none => .error message

private def annotation (key : String) : Bool :=
  key == "title" || key == "description" || key == "$comment"

private def keys (schema : Json) : Except String (List String) := do
  return (← schema.getObj?).toList.map Prod.fst |>.filter (!annotation ·)

private def only (actual allowed : List String) : Except String Unit := do
  unless actual.all (allowed.contains ·) do
    throw "unsupported schema validation keyword"

private def decodeToken : List Char → Except String (List Char)
  | [] => .ok []
  | '~' :: '0' :: rest => ('~' :: ·) <$> decodeToken rest
  | '~' :: '1' :: rest => ('/' :: ·) <$> decodeToken rest
  | '~' :: _ => .error "invalid JSON pointer escape"
  | c :: rest => (c :: ·) <$> decodeToken rest

private def resolve (definitions : Option Json) (ref : String) : Except String Json := do
  if ref.contains '%' then
    throw "percent-encoded URI fragments are unsupported"
  let tokens := ref.splitOn "/"
  unless tokens.take 2 == ["#", "definitions"] && tokens.length > 2 do
    throw "only local definition references are supported"
  let mut current ← required definitions "missing schema definitions"
  for token in tokens.drop 2 do
    let name := ⟨← decodeToken token.toList⟩
    current ← current.getObjVal? name
  return current

/-- A finite, conservative schema subset; multi-branch unions remain unsupported. -/
private def matchShape : Nat → Option Json → List String → Json → DataShape → Except String Unit
  | 0, _, _, _, _ => .error "schema depth limit exceeded"
  | fuel + 1, definitions, seen, schema, shape => do
    let names ← keys schema
    if names.isEmpty then return ()
    if names.contains "$ref" then
      only names ["$ref"]
      let ref ← (← schema.getObjVal? "$ref").getStr?
      if seen.contains ref then throw "cyclic schema reference"
      matchShape fuel definitions (ref :: seen) (← resolve definitions ref) shape
    else if names.contains "anyOf" then
      only names ["anyOf"]
      let branches ← (← schema.getObjVal? "anyOf").getArr?
      unless branches.size == 1 do
        throw "only singleton anyOf schemas are supported; branch ambiguity is unsupported"
      matchShape fuel definitions seen branches[0]! shape
    else
      let kind ← (← schema.getObjVal? "dataType").getStr?
      match shape with
      | .bytes =>
        only names ["dataType"]
        unless kind == "bytes" do throw "model bytes do not match schema"
      | .constr index fields =>
        only names ["dataType", "index", "fields"]
        unless kind == "constructor" do throw "model constructor does not match schema"
        let declaredIndex ← (← schema.getObjVal? "index").getNat?
        unless declaredIndex == index do throw "constructor index mismatch"
        let declaredFields ← (← schema.getObjVal? "fields").getArr?
        unless declaredFields.size == fields.length do throw "constructor field count mismatch"
        for (field, expected) in declaredFields.toList.zip fields do
          matchShape fuel definitions seen field expected

/-- Admission concerns declared spending inputs, without inferring roles from names. -/
def check (target : TargetDescription) (requirements : SpendingInputs) : Except String Unit := do
  unless target.plutusVersion == "v3" do throw "model requires Plutus V3"
  unless (target.parameters.getD #[]).isEmpty do throw "parameterized targets are unsupported"
  let spending := target.handlers.filter (·.purpose == some .spend)
  unless spending.size == 1 do throw "model requires exactly one declared spending handler"
  let handler ← required spending[0]? "spending handler is missing"
  let datum ← required handler.datum "spending datum schema is missing"
  let redeemer ← required handler.redeemer "spending redeemer schema is missing"
  matchShape 128 target.definitions [] datum.schema requirements.datum
  matchShape 128 target.definitions [] redeemer.schema requirements.redeemer

private abbrev Constructors := Array (Nat × Array Json)

private def collectConstructors : Nat → Option Json → List String → Json → Constructors → Except String Constructors
  | 0, _, _, _, _ => .error "schema depth limit exceeded"
  | fuel + 1, definitions, seen, schema, acc => do
    let names ← keys schema
    if names.contains "$ref" then
      only names ["$ref"]
      let ref ← schema.getObjValAs? String "$ref"
      if seen.contains ref then throw "cyclic schema reference"
      collectConstructors fuel definitions (ref :: seen) (← resolve definitions ref) acc
    else if names.contains "anyOf" then
      only names ["anyOf"]
      let branches ← (← schema.getObjVal? "anyOf").getArr?
      if branches.isEmpty then throw "empty redeemer union"
      let mut cases := acc
      for branch in branches do
        cases ← collectConstructors fuel definitions seen branch cases
      return cases
    else
      only names ["dataType", "index", "fields"]
      unless (← schema.getObjValAs? String "dataType") == "constructor" do
        throw "expected a constructor"
      let tag ← (← schema.getObjVal? "index").getNat?
      if acc.any (·.1 == tag) then throw "ambiguous constructor index"
      return acc.push (tag, ← (← schema.getObjVal? "fields").getArr?)

/-- Optional witness search hints in declaration order. An unknown or ambiguous
    alternative discards the whole list. These hints never decide admission. -/
def fieldlessSpendTags (target : TargetDescription) : Array Nat := Id.run do
  let #[handler] := target.handlers.filter (·.purpose == some .spend) | return #[]
  let some redeemer := handler.redeemer | return #[]
  let .ok cases := collectConstructors 128 target.definitions [] redeemer.schema #[] | return #[]
  if cases.any (!·.2.isEmpty) then return #[]
  return cases.map Prod.fst

namespace SimpleRecord

/-- Primitive fields understood by the record witness search. -/
inductive Kind | bytes | byteList | integer deriving BEq, Repr

private def code : Kind → Nat | .bytes => 0 | .byteList => 1 | .integer => 2
private def decode : Nat → Option Kind | 0 => some .bytes | 1 => some .byteList | 2 => some .integer | _ => none

structure Layout where
  constructorTag : Nat
  fields : List Kind
  /-- Empty only for a declared integer redeemer. -/
  actions : List Nat
  deriving BEq, Repr

/-- Numeric proof arguments only. The arity separates field kinds from action indices. -/
def pack (s : Layout) : Array Nat :=
  ([s.constructorTag, s.fields.length] ++ s.fields.map code ++ s.actions).toArray

def unpackUpTo (maxFields : Nat) : List Nat → Option Layout
  | tag :: arity :: rest => do
    guard (0 < arity && arity ≤ maxFields && rest.length ≥ arity)
    let fields ← (rest.take arity).mapM decode
    let actions := rest.drop arity
    guard (actions.eraseDups == actions)
    return ⟨tag, fields, actions⟩
  | _ => none

private def standardWidth : Nat := 3

def unpack := unpackUpTo standardWidth

/-- Follow local definitions and singleton unions only. -/
private def resolved (defs : Option Json) : Nat → Json → Except String Json
  | 0, _ => .error "unsupported depth"
  | n+1, schema => do
    let names ← keys schema
    if names.contains "$ref" then
      only names ["$ref"]
      resolved defs n (← resolve defs (← schema.getObjValAs? String "$ref"))
    else if names.contains "anyOf" then
      only names ["anyOf"]
      let #[one] ← (← schema.getObjVal? "anyOf").getArr? | throw "not a singleton"
      resolved defs n one
    else return schema

private def shape (defs : Option Json) (raw : Json) : Except String Kind := do
  let field ← resolved defs 16 raw
  let names ← keys field
  match ← field.getObjValAs? String "dataType" with
  | "bytes" => only names ["dataType"]; return .bytes
  | "integer" => only names ["dataType"]; return .integer
  | "list" =>
    only names ["dataType","items"]
    let item ← resolved defs 16 (← field.getObjVal? "items")
    only (← keys item) ["dataType"]
    unless (← item.getObjValAs? String "dataType") == "bytes" do throw "unsupported list"
    return .byteList
  | _ => throw "unsupported field"

private def record (maxFields : Nat) (target : TargetDescription) :
    Except String (Nat × List Kind × Json) := do
  let #[handler] := target.handlers.filter (·.purpose == some .spend) | throw "ambiguous spend"
  let some datum := handler.datum | throw "missing datum"
  let schema ← resolved target.definitions 16 datum.schema
  only (← keys schema) ["dataType","index","fields"]
  unless (← schema.getObjValAs? String "dataType") == "constructor" do throw "unsupported datum"
  let idx ← (← schema.getObjVal? "index").getNat?
  let fields ← (← schema.getObjVal? "fields").getArr?
  unless 0 < fields.size && fields.size ≤ maxFields do throw "unsupported arity"
  let some redeemer := handler.redeemer | throw "missing redeemer"
  return (idx, ← fields.toList.mapM (shape target.definitions), redeemer.schema)

private def layout (maxFields : Nat) (target : TargetDescription) : Except String Layout := do
  let (idx, fields, redeemer) ← record maxFields target
  let actions := fieldlessSpendTags target
  if actions.isEmpty then
    let red ← resolved target.definitions 16 redeemer
    only (← keys red) ["dataType"]
    unless (← red.getObjValAs? String "dataType") == "integer" do throw "unsupported action"
  return ⟨idx, fields, actions.toList⟩

def hints (t : TargetDescription) : Array Nat :=
  ((layout standardWidth t).toOption.map pack).getD #[]

/-- Bound the additional examples and proof arguments for acceptance search. -/
def extraLimit : Nat := 8

/-- Zero in the datum arity slot separates payload hints from the fieldless format.
    Each following action supplies its own tag, arity and primitive field kinds. -/
def acceptanceHints (maxFields : Nat) (t : TargetDescription) : Array Nat := Id.run do
  if let .ok prior := layout maxFields t then
    if prior.fields.length ≤ standardWidth then return pack prior
    return pack {prior with actions := prior.actions.take extraLimit}
  let .ok (tag, fields, redeemer) := record maxFields t | return #[]
  let .ok cases := collectConstructors 128 t.definitions [] redeemer #[] | return #[]
  let mut result := #[tag, 0, fields.length] ++ (fields.map code).toArray
  -- Validate even the alternatives beyond the search limit.
  for (index, args) in cases, i in [:cases.size] do
    if args.size > 2 then return #[]
    let .ok kinds := args.mapM (shape t.definitions) | return #[]
    if i < extraLimit then result := result ++ #[index, args.size] ++ kinds.map code
  return result

private def payloads : List Nat → Option (List (Nat × List Kind))
  | [] => some []
  | tag :: 0 :: rest => return (tag, []) :: (← payloads rest)
  | tag :: 1 :: a :: rest => return (tag, [← decode a]) :: (← payloads rest)
  | tag :: 2 :: a :: b :: rest => return (tag, [← decode a, ← decode b]) :: (← payloads rest)
  | _ => none

def unpackPayloads (maxFields : Nat) : List Nat → Option (Nat × List Kind × List (Nat × List Kind))
  | tag :: 0 :: n :: rest => do
    guard (0 < n && n ≤ maxFields && n ≤ rest.length && rest.length ≤ n + 4 * extraLimit)
    let actions ← payloads (rest.drop n)
    let tags := actions.map Prod.fst
    guard (!tags.isEmpty && tags.length ≤ extraLimit && tags.eraseDups == tags)
    return (tag, ← (rest.take n).mapM decode, actions)
  | _ => none

end SimpleRecord

end Formal.Universal.Workflow.Preparation.Compatibility
