import Formal.Universal.Properties.UP013.VestingRange.Claim
import Formal.Universal.Properties.UP013.VestingRange.Cancel
import Formal.Universal.Properties.UP013.VestingRange.Credentials

namespace Formal.Universal.Properties.UP013.VestingRange

open CardanoLedgerApi.V3 (validScriptContext)
open PlutusCore.ByteString (ByteString)
open SharedVesting (Artifact shared accepts rejects)
open VestingCredentials (keyShapeOf keyedActionsExact)
open Support (ledgerFuel)

/-- The unchanged bounded range property over every shared-model leaf. Each
    registered action proof applies at the remaining fuel after an arbitrary
    signer traversal, including one that finds no matching key. -/
theorem sharedRange (a : Artifact) (hash : ByteString) :
    statement validScriptContext (accepts a ledgerFuel) (rejects a ledgerFuel) (shared hash) := by
  apply (keyedActionsExact a hash).2
  constructor
  · rintro p ⟨key, found⟩ _ accepted _
    obtain ⟨tag, cs, fields, hd⟩ := keyShapeOf .claim p.datum key found
    rw [hd] at accepted ⊢
    exact Claim.rawRejects a hash key p tag cs fields ledgerFuel accepted
  · rintro p ⟨key, found⟩ _ accepted _
    obtain ⟨tag, other, cs, fields, hd⟩ := keyShapeOf .cancel p.datum key found
    rw [hd] at accepted ⊢
    exact Cancel.rawRejects a hash key p tag other cs fields ledgerFuel accepted

end Formal.Universal.Properties.UP013.VestingRange
