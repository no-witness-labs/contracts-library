import Formal.Universal.Properties.UP013.Tests.VestingRange.Claim
import Formal.Universal.Properties.UP013.Tests.VestingRange.Cancel
import Formal.Universal.Properties.UP013.Tests.VestingResidual

namespace Formal.Universal.Properties.UP013.Tests.VestingRange

open CardanoLedgerApi.V3 (validScriptContext)
open PlutusCore.ByteString (ByteString)
open SharedVesting (Artifact shared accepts rejects)
open VestingCredentials (keyShapeOf keyedActionsExact)
open VestingAuthorization (targetHash)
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

/-- The published later-signer control supplies a separately checked applicable
    shared transaction at each actual target hash. -/
theorem sharedRangeApplicable (a : Artifact) :
    applicability validScriptContext (accepts a ledgerFuel) (shared (targetHash a)) := by
  obtain ⟨p, valid, accepted, changed⟩ := VestingResidual.laterSignerApplicable a .claim
  exact ⟨p.val, valid, accepted, changed⟩

end Formal.Universal.Properties.UP013.Tests.VestingRange
