import Formal.Universal.Support.SolverCertificate
import Formal.Universal.Properties.UP000.Definition
import Formal.Universal.Properties.SpendingSearch
import PlutusCore.UPLC

namespace Formal.Universal.Properties.UP000
open PlutusCore.UPLC.CekMachine (State cekExecuteProgram)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.Term (Program)
open Support (noRawUnit trySolverCertificate)
open CardanoLedgerApi.V3 (ScriptContext)
open TxModels.TxM023 (Leaves)

/-- Only UP-000 opts into the larger search. The existential still uses all TxM-023 leaves. -/
def maxRecordFields : Nat := 4

open Workflow.Preparation.Compatibility.SimpleRecord

private def sample (key : PlutusCore.ByteString.ByteString) : Kind → PlutusCore.Data.Data
  | .bytes => .B key
  | .byteList => .List []
  | .integer => .I 1

private def sampleKey (index : Nat) : PlutusCore.ByteString.ByteString :=
  ⟨String.mk (List.replicate 28 (Char.ofNat (index + 3)))⟩

private def sampleFields (offset : Nat) (fields : List Kind) : List PlutusCore.Data.Data :=
  fields.zipIdx.map fun (kind, i) => sample (sampleKey (offset + i)) kind

/-- Keep the old candidates first. Avoid a product of datum and return
    values for four-field datums and constructors carrying arguments. -/
def suggestions (tags : List Nat) : List Leaves := Id.run do
  let prior := SpendingSearch.candidates tags
  let seed := TxModels.TxM016.candidates[0]'(by decide)
  let value := sample (seed.signers[0]'(by decide))
  if let some (tag, fields, actions) := unpackPayloads maxRecordFields tags then
    let datum := PlutusCore.Data.Data.Constr tag (sampleFields 0 fields)
    -- Try each tag before revisiting it. The two-key sample is in ascending order.
    let first := sampleKey 0
    let second := sampleKey 1
    let extra := [[first], [first, second], [second]].flatMap fun signers =>
      actions.map fun (n, args) =>
        let redeemer := PlutusCore.Data.Data.Constr n (sampleFields fields.length args)
        ({base := {seed with datum, redeemer, signers}} : Leaves)
    return prior ++ extra.take extraLimit
  let some layout := unpackUpTo maxRecordFields tags | return prior
  if layout.fields.length != maxRecordFields then return prior
  let base := {seed with datum := .Constr layout.constructorTag (layout.fields.map value)}
  if layout.actions.isEmpty then
    return prior ++ [⟨{base with redeemer := .I 0}, some 1⟩]
  -- Try all tags at the original start before varying only the lower bound.
  let starts := if layout.fields.contains .integer then
      (TxModels.TxM016.candidates.map (·.validFrom)).eraseDups
    else [base.validFrom]
  let extra := starts.flatMap fun validFrom =>
    (layout.actions.take extraLimit).map fun tag =>
      ({base := {base with validFrom, redeemer := .Constr tag []}} : Leaves)
  return prior ++ extra.take extraLimit

private structure PaymentAmounts where
  ownAda : Int
  fee : Int
  validFrom : Int
  firstAda : Int

private def PaymentAmounts.leaves (p : PaymentAmounts) : Leaves :=
  ⟨TxModels.TxM016.twoKeyPayments p.ownAda p.fee p.validFrom p.firstAda, none⟩

private def twoPaymentContext (ctx : Leaves → ScriptContext) (p : PaymentAmounts) : ScriptContext :=
  ctx p.leaves

/-- An accepted member of the two-payment subfamily witnesses the original existential. -/
private theorem ofTwoPayments (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop)
    (ctx : Leaves → ScriptContext) :
    statement valid accepts (twoPaymentContext ctx) → statement valid accepts ctx :=
  fun ⟨p, h⟩ => ⟨p.leaves, h⟩

private def isUnit : State → Bool
  | .Halt (.VCon .Unit) => true
  | _ => false

private theorem unitSound (s : State) (h : isUnit s = true) : s = .Halt (.VCon .Unit) := by
  unfold isUnit at h
  split at h <;> first | rfl | contradiction

/-- Every serialized script context is a Plutus datum. A proof of bounded
    nonacceptance on all raw data excludes every modeled acceptance witness. -/
private theorem noWitness {A : Type} (p : Program) (fuel : Nat)
    (valid : ScriptContext → Bool) (ctx : A → ScriptContext)
    (none : noRawUnit p fuel) :
    ¬ statement valid (fun c => cekExecuteProgram p [toTerm c] fuel = .Halt (.VCon .Unit)) ctx :=
  fun ⟨_, _, accepted⟩ => none _ accepted

open Lean Elab Tactic Meta in
def tryNoWitness : TacticM Bool := do
  let attempt ← `(tactic| refine (iff_false_intro
    (noWitness _ _ _ _ (by unfold noRawUnit; intro d; blaster))).2 ?_)
  trySolverCertificate attempt ``False "UP-000 auxiliary nonacceptance proof"

open Lean Elab Tactic in
/-- Prove UP-000 by exhibiting a model-valid transaction that reaches unit on
the supplied program at its declared bound. After the concrete examples, try
symbolic two-payment transactions and bounded nonacceptance before
searching the entire original family. -/
elab "verifyUP000" tags:num* : tactic => do
  let hints := tags.toList.map (·.getNat)
  let inputs := quote hints
  for n in [:(suggestions hints).length] do
    let i := Syntax.mkNumLit (toString n)
    let attempt ← `(tactic| exact ⟨(suggestions $inputs)[$i]'(by decide),
      by native_decide, unitSound _ (by native_decide)⟩)
    let solved ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
      evalTactic attempt
      unless (← getGoals).isEmpty do throwError "incomplete witness"
    if solved then
      logInfo m!"UP-000 TxM-023 verified native witness {n}"
      return
  let before ← saveState
  let solved ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
    evalTactic (← `(tactic| apply ofTwoPayments; unfold statement; blaster))
    unless (← getUnsolvedGoals).isEmpty do throwError "incomplete symbolic witness search"
  if solved then
    logInfo "UP-000 TxM-023 proved existence in the symbolic two-payment search"
    return
  -- Discard diagnostics from the subfamily before checking the full existential.
  before.restore
  if ← tryNoWitness then
    logInfo "UP-000 TxM-023 proved no serialized input can reach unit"
  else
    logInfo "UP-000 TxM-023 searching the full model"
  evalTactic (← `(tactic| blaster))
end Formal.Universal.Properties.UP000
