import Formal.Universal.Properties.UP012.SignerPosition
import Formal.Universal.Properties.UP012.WitnessSearch
import Formal.Universal.TxModels.Definitions.TxM024
import Formal.Universal.TxModels.Definitions.TxM007
import Formal.Universal.TxModels.Definitions.TxM008
import Formal.Universal.TxModels.Definitions.TxM009

namespace Formal.Universal.Properties.UP012.Tests

open CardanoLedgerApi.V3 (ScriptContext PubKeyHash)
open Formal.Universal.Support (signatoriesOf withSignatories)
open Formal.Universal.TxModels

example (p : TxM007.ClaimLeaves) : signatoriesOf (TxM007.claim p) = [p.signer] := rfl
example (p : TxM008.CancelLeaves) : signatoriesOf (TxM008.cancel p) = [p.signer] := rfl
example (p : TxM009.SpendLeaves) : signatoriesOf (TxM009.spend p) = [p.signer] := rfl

example (ctx : ScriptContext) (first second : PubKeyHash) :
    signatoriesOf (dropSignerAt 1 (withSignatories ctx [first, second])) = [first] := rfl

example {A : Type} (index : Nat) (ctx : A → ScriptContext)
    (valid : ScriptContext → Bool) (accepts : ScriptContext → Prop) :
    ¬ applicabilityAt index valid accepts (fun p => withSignatories (ctx p) []) :=
  unsigned_inapplicable _ _ _ _ (fun _ => rfl)

/-- The retained shared inputs preserve the mutation exactly. A finite end
    survives removal of the first signer with both endpoints unchanged. -/
example (hash : PlutusCore.ByteString.ByteString) (p : TxM016.Leaves) (n : Nat) :
    withoutFirstSigner (TxM024.spend hash .timed ⟨p, none⟩) =
      withoutFirstSigner (TxM020.spend hash .shared p) ∧
    withoutFirstSigner (TxM024.spend hash .timed ⟨p, some n⟩) =
      TxM023.setWindow (withoutFirstSigner (TxM020.spend hash .shared p))
        p.validFrom (TxM023.endAt p.validFrom n) := ⟨rfl, rfl⟩

-- Every component receives the numeric arguments. A narrow proof must
-- ignore them and continue with its original statement.
/-- info: ✅ Valid -/
#guard_msgs (info, error) in
example : statement (fun _ => false) (fun _ => True) (fun _ => False)
    (TxM024.spend "hash" .keyDatum) := by
  unfold statement
  verifyUP012 0 1 0 0

end Formal.Universal.Properties.UP012.Tests
