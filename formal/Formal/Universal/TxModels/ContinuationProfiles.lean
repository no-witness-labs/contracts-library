import Formal.Universal.TxModels.OrderProfiles

namespace Formal.Universal.TxModels.TxM021

/-- Claim retains a separate one-continuation result. The larger family also
    allows two continuations with independent staking credentials and datums. -/
inductive Profile where
  | spend | claim | claimWide | cancel | indexed | unordered | update | ratify | rotate
  deriving DecidableEq, Repr

def Profile.action : Profile → TxM019.Action
  | .spend => .spend
  | .claim | .claimWide => .claim
  | .cancel => .cancel
  | .indexed => .indexed
  | .unordered => .unordered
  | .update => .update
  | .ratify => .ratify
  | .rotate => .rotate

def Profile.name : Profile → String
  | .claimWide => "claimWide"
  | other => other.action.name

def profiles : Array Profile :=
  #[.spend, .claim, .claimWide, .cancel, .indexed, .unordered, .update, .ratify, .rotate]

end Formal.Universal.TxModels.TxM021
