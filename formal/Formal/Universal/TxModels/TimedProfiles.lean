import Formal.Universal.TxModels.Definitions.TxM020

namespace Formal.Universal.TxModels.TxM024

open Workflow (TargetDescription)

inductive Profile where
  | claim | cancel | keyDatum | shared | timed
  deriving DecidableEq

def signerProfiles : Array Profile := #[.claim, .cancel, .keyDatum, .shared, .timed]
def rangeProfiles : Array Profile := #[.claim, .cancel, .shared, .timed]

def Profile.name : Profile → String
  | .claim => "claim"
  | .cancel => "cancel"
  | .keyDatum => "keyDatum"
  | .shared => "shared"
  | .timed => "timed"

/-- Select the broad family only after the outer model has admitted the target. -/
def appliesTo : Profile → TargetDescription → Bool
  | .shared => TxM018.admitsVesting
  | .timed => fun t => !TxM018.admitsVesting t
  | _ => fun _ => true

def skipReason : Profile → TargetDescription → Option String
  | .claim => TxM020.skipReason .claim
  | .cancel => TxM020.skipReason .cancel
  | .keyDatum => TxM020.skipReason .keyDatum
  | .shared | .timed => fun _ => none

end Formal.Universal.TxModels.TxM024
