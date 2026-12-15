import Formal.Universal.TxModels.Definitions.TxM007
import Formal.Universal.TxModels.Definitions.TxM008
import Formal.Universal.TxModels.Definitions.TxM016

namespace Formal.Universal.TxModels.TxM018

open CardanoLedgerApi.V3 (PubKeyHash ScriptContext)
open CardanoLedgerApi.IsData.Class.IsData (toData)
open PlutusCore.ByteString (ByteString)
open SpendingShape (Shape)
open Vesting
open Formal.Universal.Workflow (TargetDescription)

inductive Profile where
  | shared | claim | cancel
  deriving DecidableEq

def Leaves : Profile → Type
  | .shared => TxM016.Leaves
  | .claim => TxM007.ClaimLeaves
  | .cancel => TxM008.CancelLeaves

def vestingClaim (p : TxM007.ClaimLeaves) : Shape :=
  let datum := vestingDatum p.beneficiary p.locker p.name p.total p.start p.finish p.recovery
  { script := p.script, prevTx := p.prevTx, txId := p.txId, validFrom := p.now
    ownAda := p.scriptAda, fee := p.fee, datum, redeemer := toData Types.VestingRedeemer.Claim
    asset := some ⟨vestedPolicy, p.name, p.total⟩, feeInput := some (p.signer, p.feeInputAda)
    outputs := .two (.continuation datum) p.keptAda p.kept (.key p.signer) }

def vestingCancel (p : TxM008.CancelLeaves) : Shape := {
  script := p.script, prevTx := p.prevTx, txId := p.txId, validFrom := p.now
  ownAda := p.scriptAda, fee := p.fee
  datum := vestingDatum p.beneficiary p.locker p.name p.total p.start p.finish p.recovery
  redeemer := toData Types.VestingRedeemer.Cancel, asset := some ⟨vestedPolicy, p.name, p.total⟩
  feeInput := some (p.signer, p.feeInputAda), outputs := .one (.key p.signer) }

/-- All three profiles feed the same spending constructor. The broad profile binds
    the hash to the selected validator. The vesting profiles retain their original
    symbolic hash, single signer, datum and action-specific output geometry. -/
private def shape (targetHash : ByteString) : (part : Profile) → Leaves part → Shape × List PubKeyHash
  | .shared, p => (p.shape targetHash, p.signers)
  | .claim, p => (vestingClaim p, [p.signer])
  | .cancel, p => (vestingCancel p, [p.signer])

def spend (targetHash : ByteString) (part : Profile) (p : Leaves part) : ScriptContext :=
  let (s, signers) := shape targetHash part p
  SpendingShape.context s signers

/-- The two historical action profiles use the original pinned-spending rule. -/
def admitsVesting (target : TargetDescription) : Bool :=
  target.isPinnedSpending Artifacts.LinearVesting.compiledPrograms

def metadata : Metadata := {
  id := "TxM-018"
  title := "Hash-bound spending with pinned vesting profiles"
  plutus_version := "v3"
  description := "One spending input, optional ADA funding and one or two balanced outputs. " ++
    "General spending binds the script credential to the selected program. The two pinned " ++
    "vesting programs additionally admit the entire historical Claim and Cancel families, " ++
    "including their symbolic script credentials." }

def runnable : Runnable := {
  metadata, context := ``spend, admission := .unparameterizedSpendingV3, bindTargetHash := true }

end Formal.Universal.TxModels.TxM018
