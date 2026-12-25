import Formal.Universal.TxModels.Definitions.TxM023
import Formal.Universal.Workflow.Preparation.Compatibility

/-! Optional spending suggestions. The schema gives the field types and tags.
    None of the sample values restricts the model or establishes an obligation. -/

namespace Formal.Universal.Properties.SpendingSearch

open TxModels
open Workflow.Preparation.Compatibility.SimpleRecord
open PlutusCore.Data (Data)
open PlutusCore.ByteString (ByteString)

private def key (n : Nat) : ByteString := ⟨String.mk (List.replicate 28 (Char.ofNat n))⟩

private def variants (original : Bool) : Kind → List Data
  | .bytes => if original then [.B (key 3)] else [.B (key 3), .B (key 4)]
  | .byteList => [.List [], .List [.B (key 4)]]
  | .integer => if original then [.I 1] else [.I 1, .I 2]

private def combinations (original : Bool) : List Kind → List (List Data)
  | [] => [[]]
  | k :: ks => (variants original k).flatMap fun x => (combinations original ks).map (x :: ·)

private def layouts (s : Layout) (original : Bool) : List Data :=
  (combinations original s.fields).map (.Constr s.constructorTag ·)

private def form (input : Data) (action : Nat) (dest : SpendingShape.Destination) : TxM016.Leaves :=
  let seed := TxM016.candidates[0]'(by decide)
  { seed with datum := input, redeemer := .Constr action [], feeInput := some (key 3, seed.fee + 2000000)
              outputs := .two dest seed.ownAda 0 (.key (key 3)) }

private def forAction (s : Layout) (n : Nat) : List TxM016.Leaves :=
  let destinations := .key (key 3) :: (layouts s false).map SpendingShape.Destination.continuation
  (layouts s true).flatMap fun input => destinations.map (form input n)

/-- A second small search varies integer fields independently around zero.
    The finite end is exclusive. A width of two passes the ledger predicate. -/
private def numeric : List Kind → List (List Data)
  | [] => [[]]
  | k :: ks =>
    let values := if k == .integer then [.I 0, .I 1, .I 2] else variants true k
    values.flatMap fun x => (numeric ks).map (x :: ·)

def records (tags : List Nat) : List TxM016.Leaves :=
  match unpack tags with
  | none => []
  | some s => s.actions.flatMap (forAction s)

def windows (tags : List Nat) : List TxM023.Leaves :=
  match unpack tags with
  | none => []
  | some s =>
    if !s.actions.isEmpty then [] else
    let seed := TxM016.candidates[0]'(by decide)
    (numeric s.fields).map fun args =>
      { base := { seed with datum := .Constr s.constructorTag args, redeemer := .I 0 }
        extra := some 1 }

/-- Pair a return with the previous datum, or a finite spend with one
    extra millisecond. The validator decides whether either change matters. -/
def variations (tags : List Nat) : List (TxM023.Leaves × TxM023.Leaves) :=
  let returns := (records tags).filterMap fun p =>
    match p.outputs with
    | .two (.continuation next) ada qty last =>
      if next == p.datum then none else
      let previous := {p with outputs := .two (.continuation p.datum) ada qty last}
      some ((⟨p, none⟩, ⟨previous, none⟩) : TxM023.Leaves × TxM023.Leaves)
    | _ => none
  returns ++ (windows tags).map fun p => (p, {p with extra := p.extra.map Nat.succ})

def candidates (tags : List Nat) : List TxM023.Leaves :=
  ((TxM016.candidates ++ records tags).map (fun p => ⟨p, none⟩)) ++ windows tags

/-- Wider opt-in suggestions share a bound with the blueprint reader.
    The standard candidate search remains available to other properties. -/
def maxRecordFields : Nat := 4

private def sample (key : ByteString) : Kind → Data
  | .bytes => .B key
  | .byteList => .List []
  | .integer => .I 1

/-- The first two sample keys are the signer and recipient of the single payment. -/
def sampleKey (index : Nat) : ByteString := key (index + 3)

private def sampleFields (offset : Nat) (fields : List Kind) : List Data :=
  fields.zipIdx.map fun (kind, i) => sample (sampleKey (offset + i)) kind

/-- Keep the old candidates first. Avoid a product of datum and return
    values for four-field datums and constructors carrying arguments. -/
def acceptanceCandidates (tags : List Nat) : List TxM023.Leaves := Id.run do
  let prior := candidates tags
  let seed := TxM016.candidates[0]'(by decide)
  let value := sample (seed.signers[0]'(by decide))
  if let some (tag, fields, actions) := unpackPayloads maxRecordFields tags then
    let datum := Data.Constr tag (sampleFields 0 fields)
    -- Try each tag before revisiting it. The two-key sample is in ascending order.
    let first := sampleKey 0
    let second := sampleKey 1
    let extra := [[first], [first, second], [second]].flatMap fun signers =>
      actions.map fun (n, args) =>
        let redeemer := Data.Constr n (sampleFields fields.length args)
        ({base := {seed with datum, redeemer, signers}} : TxM023.Leaves)
    return prior ++ extra.take extraLimit
  let some layout := unpackUpTo maxRecordFields tags | return prior
  if layout.fields.length != maxRecordFields then return prior
  let base := {seed with datum := .Constr layout.constructorTag (layout.fields.map value)}
  if layout.actions.isEmpty then
    return prior ++ [⟨{base with redeemer := .I 0}, some 1⟩]
  -- Try all tags at the original start before varying only the lower bound.
  let starts := if layout.fields.contains .integer then
      (TxM016.candidates.map (·.validFrom)).eraseDups
    else [base.validFrom]
  let extra := starts.flatMap fun validFrom =>
    (layout.actions.take extraLimit).map fun tag =>
      ({base := {base with validFrom, redeemer := .Constr tag []}} : TxM023.Leaves)
  return prior ++ extra.take extraLimit

/-- Prepare the schema once. Each byte field gets its own sample key and
    the single integer field stays symbolic. -/
def fundedLayout? (tags : List Nat) : Option (Nat × List (Option Nat) × List Nat) := do
  let layout ← unpackUpTo maxRecordFields tags
  guard (!layout.actions.isEmpty && layout.fields.count .integer == 1)
  let mut keys := 0
  let mut slots := #[]
  for kind in layout.fields do
    match kind with
    | .bytes =>
      slots := slots.push (some keys)
      keys := keys + 1
    | .integer => slots := slots.push none
    | .byteList => failure
  guard (keys ≥ 2)
  return (layout.constructorTag, slots.toList, layout.actions.take extraLimit)

structure RecordPayment where
  total : Int
  field : Int
  tag : Int

def funded (ctor : Nat) (slots : List (Option Nat)) (p : RecordPayment) : TxM023.Leaves :=
  let seed := TxM016.candidates[0]'(by decide)
  let fields := slots.map fun slot => match slot with
    | some i => Data.B (sampleKey i)
    | none => Data.I p.field
  ⟨{seed with
    ownAda := p.total
    datum := .Constr ctor fields
    redeemer := .Constr p.tag []
    feeInput := some (sampleKey 3, seed.fee)}, none⟩

end Formal.Universal.Properties.SpendingSearch
