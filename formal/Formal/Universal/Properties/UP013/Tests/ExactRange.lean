import Formal.Universal.Properties.UP013.TimedRange

namespace Formal.Universal.Properties.UP013.Tests.ExactRange

open CardanoLedgerApi.V3 (ScriptContext validScriptContext)
open CardanoLedgerApi.IsData.Class (toTerm)
open PlutusCore.UPLC.Term (Program Term)
open PlutusCore.UPLC.CekMachine (cekExecuteProgram)
open Support (rejectedWithin)

private def spend := TxModels.TxM023.spend ⟨String.mk (List.replicate 28 's')⟩

private def fields (t : Term) : Term :=
  .Apply (.Force (.Force (.Builtin .SndPair))) (.Apply (.Builtin .UnConstrData) t)

private def atIndex (t : Term) (n : Nat) : Term :=
  let xs := Nat.repeat (fun x => Term.Apply (.Force (.Builtin .TailList)) x) n (fields t)
  .Apply (.Force (.Builtin .HeadList)) xs

private def branch (arg : Term) (d : PlutusCore.Data.Data) (yes no : Term) : Term :=
  let eq := Term.Apply (.Apply (.Builtin .EqualsData) arg) (.Const (.Data d))
  let select := Term.Apply (.Force (.Builtin .IfThenElse)) eq
  .Force (.Apply (.Apply select (.Delay yes)) (.Delay no))

-- The first candidate has a finite start and no upper bound. Its action
-- accepts that range and rejects the fully unbounded replacement.
def program : Program :=
  let range := atIndex (atIndex (.Var "ctx") 0) 7
  let checkRangeField := branch range rangeAlways .Error (.Const .Unit)
  .Program (.Version 1 1 0) (.Lam "ctx" (branch (atIndex (.Var "ctx") 1) (.Constr 0 []) checkRangeField .Error))

private def accepts (c : ScriptContext) : Prop :=
  cekExecuteProgram program [toTerm c] 1000000 = .Halt (.VCon .Unit)

private def rejects (c : ScriptContext) : Prop :=
  rejectedWithin program [toTerm c] 1000000

example : applicability validScriptContext accepts spend := by
  unfold applicability
  verifyTimedRange

/--
info: UP-013 uniform error on the fully unbounded range: ✅ Valid
---
info: UP-013 timed proved explicit error on the unbounded replacement
---
info: ✅ Valid
-/
#guard_msgs (info, error) in
example : statement validScriptContext accepts rejects spend := by
  unfold statement
  verifyTimedRange

end Formal.Universal.Properties.UP013.Tests.ExactRange
