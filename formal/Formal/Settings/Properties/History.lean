import Formal.Settings.Properties.Supply
import Formal.Settings.Properties.Burn
import Formal.Settings.Properties.MultiTx

/-!
# Settings: custody from launch

A history begins with a genuine launch from zero supply under its policy.
Each later transaction consumes a subset of the UTxO set, which may be
disjoint from the live Settings output. The proofs use per-token balance
and the ledger rule that an input cannot be spent twice. They derive the
supply bound and live holder needed by SET-018.
-/

set_option autoImplicit false

namespace Formal.Settings.Properties.Ledger

open CardanoLedgerApi.V3
open Formal.Settings.Spec
open Formal.Settings.Common
open Formal.Settings.Properties.MultiTx (Launch WellFormed)

/-- A nonzero change under the policy has an accepted minting purpose
with its recorded redeemer. This premise does not select Mint or Burn. -/
def PolicyAccepted (p : Params) (policy : CurrencySymbol) (tx : TxInfo) : Prop :=
  (∃ name, valueOf policy name tx.txInfoMint ≠ 0) →
  ∃ r, findRedeemer (.Minting policy) tx.txInfoRedeemers = some r ∧
    specAccepts p ⟨tx, r, .MintingScript policy⟩ = true

/-- Transactions after launch cannot spend inputs already spent by the launch.
Both script premises express acceptance in the model. -/
structure Later (p : Params) (l : Launch) (before : List TxInInfo)
    (tx : TxInfo) (after : List TxInInfo) : Prop extends Transition p l.policy before tx after where
  singleUse : ∀ ref, resolveInput ref l.ctx.scriptContextTxInfo.txInfoInputs ≠ none →
    resolveInput ref tx.txInfoInputs = none
  minting : PolicyAccepted p l.policy tx
  spending : SpendsAccepted p l.policy tx

/-- The start output is the one selected by the launch, including its staking
credential. There is no premise about which subsequent outputs hold the NFT. -/
inductive History (p : Params) (l : Launch) (start : TxOut) : List TxInInfo → Prop where
  | launch {before after}
      (empty : ∀ name, supply { p with tokenName := name } l.policy before = 0)
      (accepted : l.Accepted p)
      (selected : outputAt l.ctx.scriptContextTxInfo.txInfoOutputs l.outIx = some start)
      (canonical : validTxOutValue start.txOutValue = true)
      (step : Transition p l.policy before l.ctx.scriptContextTxInfo after) :
      History p l start after
  | next {before tx after} (past : History p l start before)
      (step : Later p l before tx after) : History p l start after

/-- Each holder keeps the launch address and non-ADA value and carries
an inline datum with paired pending fields. -/
structure AtLaunchAddress (start o : TxOut) : Prop where
  address : o.txOutAddress = start.txOutAddress
  assets : withoutLovelace o.txOutValue = withoutLovelace start.txOutValue
  datum : ∃ d, o.txOutDatum = .OutputDatum (datumData d) ∧ WellFormed d

structure Invariant (p : Params) (l : Launch) (start : TxOut) (utxos : List TxInInfo) : Prop where
  launched : l.Accepted p
  script : start.txOutAddress.addressCredential = .ScriptCredential l.policy
  cap : supply p l.policy utxos ≤ 1
  other : ∀ name, name ≠ p.tokenName → supply { p with tokenName := name } l.policy utxos = 0
  custody : ∀ i ∈ utxos, 0 < nftUnits p l.policy i.txInInfoResolved →
    AtLaunchAddress start i.txInInfoResolved

variable {p : Params} {l : Launch} {start : TxOut}
  {before after : List TxInInfo} {tx : TxInfo}

/-! ## The seed prevents further issuance -/

theorem Later.no_mint (step : Later p l before tx after) (hl : l.Accepted p)
    (name : TokenName) : valueOf l.policy name tx.txInfoMint ≤ 0 := by
  apply Int.le_of_not_gt
  intro hpos
  obtain ⟨r, _, ha⟩ := step.minting ⟨name, Int.ne_of_gt hpos⟩
  let ctx : ScriptContext := ⟨tx, r, .MintingScript l.policy⟩
  change specAccepts p ctx = true at ha
  have hsi : ctx.scriptContextScriptInfo = .MintingScript l.policy := rfl
  cases hr : mintRedeemerOf ctx with
  | none => simp [specAccepts, hsi, specMint, hr] at ha
  | some action =>
    cases action with
    | mint ix =>
      obtain ⟨i, hi⟩ := Mint.mint_requires_seed hl.2.1 hl.2.2 hl.1
      obtain ⟨j, hj⟩ := Mint.mint_requires_seed hsi hr ha
      change resolveInput p.seedUtxo tx.txInfoInputs = some j at hj
      rw [step.singleUse p.seedUtxo (by rw [hi]; simp)] at hj
      contradiction
    | burn =>
      obtain ⟨key, hburn⟩ := Burn.burn_requires_one_token hsi hr ha
      obtain ⟨_, _, hq⟩ := singleton_quantity (info := tx) step.validMint hburn
      rw [hq] at hpos
      split at hpos <;> revert hpos <;> decide

private theorem balance_le {a b : Nat} {z : Int}
    (h : (a : Int) = (b : Int) + z) (hn : z ≤ 0) : a ≤ b := by omega

theorem Later.nonincreasing (step : Later p l before tx after) (hl : l.Accepted p)
    (name : TokenName) :
    supply { p with tokenName := name } l.policy after ≤
      supply { p with tokenName := name } l.policy before :=
  balance_le (step.balance name) (step.no_mint hl name)

/-! ## Launch -/

theorem launch_invariant
    (empty : ∀ name, supply { p with tokenName := name } l.policy before = 0)
    (accepted : l.Accepted p)
    (selected : outputAt l.ctx.scriptContextTxInfo.txInfoOutputs l.outIx = some start)
    (canonical : validTxOutValue start.txOutValue = true)
    (step : Transition p l.policy before l.ctx.scriptContextTxInfo after) :
    Invariant p l start after ∧ supply p l.policy after = 1 := by
  obtain ⟨ha, hsi, hr⟩ := accepted
  obtain ⟨o, c, ho, hscript, hnft, _, hdat, _⟩ := Mint.mint_requires_output hsi hr ha
  rw [selected] at ho
  cases ho
  obtain ⟨_, hkey, hq⟩ := singleton_quantity step.validMint (Mint.mint_requires_one_token hsi hr ha)
  cases hkey
  have balance := step.balance
  have hone := balance p.tokenName
  rw [empty, hq, if_pos rfl] at hone
  change (supply p l.policy after : Int) = _ at hone
  have hsupply : supply p l.policy after = 1 := by omega
  have hcap : supply p l.policy after ≤ 1 := by omega
  have hmem := step.output_mem (created_mem selected)
  have hunit := nftUnits_of_holdsOnlyNft (p := p) (o := start) canonical hnft
  refine ⟨⟨⟨ha, hsi, hr⟩, hscript, hcap, ?_, ?_⟩, hsupply⟩
  · intro name hne
    have he := balance name
    rw [empty, hq, if_neg hne] at he
    omega
  · intro i hi hp
    have eq := (unique_holder hcap hi hp hmem (by change 0 < nftUnits p l.policy start; omega)).1
    subst i
    exact ⟨rfl, rfl, ⟨c, none, none⟩, hdat, rfl⟩

end Formal.Settings.Properties.Ledger
