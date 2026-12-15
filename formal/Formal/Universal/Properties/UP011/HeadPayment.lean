import Formal.Universal.Properties.UP011.Definition
import Formal.Universal.Properties.UP007.HeadStake

namespace Formal.Universal.Properties.UP011.HeadPayment

open UP007.HeadStake
open CardanoLedgerApi.IsData.Class (toTerm)
open CardanoLedgerApi.V3 (ScriptContext)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.Term (Program)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)

/-- A changed payment credential may be a key or another script. The stake,
    datum, value and output order stay fixed in both cases. -/
theorem applies (prog : Program) (cert : Certificate prog) (hash : ByteString) (bound : Nat)
    (valid : ScriptContext → Bool) :
    statement valid
      (fun c => cekExecuteProgram prog [toTerm c] bound = .Halt (.VCon .Unit))
      (fun c => Support.rejectedWithin prog [toTerm c] bound) (TxModels.TxM016.spend hash) := by
  intro q replacement _ accepted redirected different _
  refine addressEdit prog cert hash bound q
    (fun a => { a with addressCredential := replacement })
    (fun a => a.addressCredential == replacement) accepted redirected different ?_
  intro ne
  apply beq_eq_false_iff_ne.mpr
  intro eq
  cases replacement with
  | PubKeyCredential _ => cases eq
  | ScriptCredential other =>
    cases eq
    simp at ne

end Formal.Universal.Properties.UP011.HeadPayment
