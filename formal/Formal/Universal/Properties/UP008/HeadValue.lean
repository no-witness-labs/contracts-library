import Formal.Universal.Properties.UP007.SignedTransition
import Formal.Universal.Properties.UP008.FirstJunk

set_option autoImplicit false

namespace Formal.Universal.Properties.UP008.HeadValue

open UP007.HeadStake UP007.SignedTransition
open FirstJunk (fund junk)
open TxModels Support.Continuations
open CardanoLedgerApi.IsData.Class (IsData toTerm)
open CardanoLedgerApi.V3 (ScriptContext)
open CardanoLedgerApi.V2.Contexts (txInfoOutputsToListData)
open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open UP013.VestingRange.Composition (unitHalt)

/-- A key head is incompatible with redirect rejection. At a script head,
    appending the asset changes the serialized map even when funding adds
    another input and output. -/
theorem applies (prog : Program) (paths : Paths prog)
    (hash : ByteString) (bound : Nat) (valid : ScriptContext → Bool) :
    UP008.statement valid
      (fun c => cekExecuteProgram prog [toTerm c] bound = .Halt (.VCon .Unit))
      (fun c => Support.rejectedWithin prog [toTerm c] bound) (TxM016.spend hash) := by
  intro q ref amount _ accepted redirected _
  obtain ⟨own, other, d, first, os, sp, inputs, refs, adr, outs, _, layout⟩ :=
    FirstOutput.covered hash q
  let c := TxM016.spend hash q
  rcases layout with ⟨k, key⟩ | ⟨sc, script⟩
  · exact False.elim (keyImpossible (certificate paths).keyTail sp inputs refs adr outs k key accepted redirected)
  let funded := fund c ref amount
  let changed := {first with txOutValue := List.append first.txOutValue [junk]}
  let rest := os ++ [TxBuilder.toKey unrelatedKey (TxBuilder.ada amount)]
  let more := other ++ [⟨ref, TxBuilder.toKey unrelatedKey (TxBuilder.adaAnd amount lastPolicy lastPolicy 1)⟩]
  obtain ⟨fi, exactChange⟩ := FirstJunk.fundFirst sp inputs outs adr script ref amount
  have fs : funded.scriptContextScriptInfo = .SpendingScript own.txInInfoOutRef (some d) := sp
  let f := frame hash c own other first
  let g := frame hash funded own more changed
  have different : f.value ≠ g.value := by
    change Data.Map first.txOutValue ≠ Data.Map (List.append first.txOutValue [junk])
    intro same
    have lengths := congrArg List.length (Data.Map.inj same)
    simp [List.append_eq] at lengths
  change cekExecuteProgram prog [toTerm (withOutputs c c.scriptContextTxInfo.txInfoOutputs)]
    bound = unitHalt at accepted
  have out : c.scriptContextTxInfo.txInfoOutputs = first :: os := outs
  rw [out, encode hash c own other d sp inputs refs adr] at accepted
  change Support.rejectedWithin prog [toTerm (addJunkFrom c ref amount)] bound
  rw [exactChange, encode hash funded own more d fs fi refs adr]
  exact (atBound (rejectValue paths f g c.scriptContextRedeemer d
    (IsData.toData first.txOutAddress) (IsData.toData changed.txOutAddress)
    (txInfoOutputsToListData os) (txInfoOutputsToListData rest) rfl rfl different) accepted).2 rfl

end Formal.Universal.Properties.UP008.HeadValue
