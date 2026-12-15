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

end Formal.Universal.Properties.SpendingSearch
