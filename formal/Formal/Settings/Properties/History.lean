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

/-! ## Updates and unrelated transactions -/

private theorem nonnegative_change {a b : Nat} {z : Int}
    (h : (a : Int) = (b : Int) + z) (hba : b ≤ a) : 0 ≤ z := by omega

/-- If a unit survives, Close cannot burn some other name under the same
policy. No other name had any supply, and this one has at most one unit. -/
private theorem no_burn_of_surviving_state (inv : Invariant p l start before)
    (step : Later p l before tx after) (hs : 0 < supply p l.policy after) (name : TokenName) :
    0 ≤ valueOf l.policy name tx.txInfoMint := by
  apply nonnegative_change (step.balance name)
  by_cases h : name = p.tokenName
  · subst name
    exact Nat.le_trans inv.cap hs
  · rw [inv.other name h]
    exact Nat.zero_le _

/-- An accepted spend of the holder must produce the indexed continuation
when the ledger rules out a negative mint under this policy. -/
private theorem update_preserves_state {ctx : ScriptContext} {own : TxOut}
    (hscript : start.txOutAddress.addressCredential = .ScriptCredential l.policy)
    (hsrc : AtLaunchAddress start own)
    (hw : ownInputOf ctx = some own) (ha : specAccepts p ctx = true)
    (hv : Contexts.validMintValue ctx.scriptContextTxInfo.txInfoMint = true)
    (hn : ∀ name, 0 ≤ valueOf l.policy name ctx.scriptContextTxInfo.txInfoMint) :
    ∃ ix o, outputAt ctx.scriptContextTxInfo.txInfoOutputs ix = some o ∧
      AtLaunchAddress start o := by
  obtain ⟨d, r, hd, hr, _⟩ := spend_parts hw ha
  let s : MultiTx.Step := ⟨ctx, own, d, r⟩
  have hs : s.Accepted p := ⟨ha, hw, hd, hr⟩
  have cont : ∃ ix o, outputAt ctx.scriptContextTxInfo.txInfoOutputs ix = some o ∧
      s.cont = some o ∧ o.txOutAddress = own.txOutAddress ∧
      withoutLovelace o.txOutValue = withoutLovelace own.txOutValue := by
    cases r with
    | propose ix =>
      obtain ⟨o, _, ho, haddr, _, _, hval, _⟩ :=
        Propose.propose_requires_continuation hw hd hr ha
      exact ⟨ix, o, ho, ho, haddr, hval⟩
    | apply ix =>
      obtain ⟨o, _, ho, haddr, _, _, hval, _⟩ :=
        Apply.apply_requires_continuation hw hd hr ha
      exact ⟨ix, o, ho, ho, haddr, hval⟩
    | close =>
      obtain ⟨sh, key, q, hsh, hm, hq⟩ := Close.close_requires_burn hw hr ha
      simp [scriptHashOf, hsrc.address, hscript] at hsh
      subst sh
      obtain ⟨name, _, hval⟩ := singleton_quantity (info := ctx.scriptContextTxInfo) hv hm
      have h := hn name
      rw [hval, if_pos rfl] at h
      exact absurd h (Int.not_le.mpr hq)
  obtain ⟨ix, o, ho, hc, haddr, hval⟩ := cont
  exact ⟨ix, o, ho, haddr.trans hsrc.address, hval.trans hsrc.assets,
    MultiTx.live_output_wellformed (p := p) (.inr ⟨s, hs, hc⟩)⟩

private theorem positive_input {a b : Nat} {z : Int}
    (h : (a : Int) = (b : Int) + z) (hz : z ≤ 0) (ha : 0 < a) : 0 < b := by omega

theorem Invariant.preserved (inv : Invariant p l start before)
    (step : Later p l before tx after) : Invariant p l start after := by
  have hcap : supply p l.policy after ≤ 1 :=
    Nat.le_trans (step.nonincreasing inv.launched p.tokenName) inv.cap
  refine ⟨inv.launched, inv.script, hcap, ?_, ?_⟩
  · intro name hne
    have hn := step.nonincreasing inv.launched name
    rw [inv.other name hne] at hn
    omega
  intro i hi hp
  obtain ⟨unchanged, hpre, hpost⟩ := step.frame
  rcases List.mem_append.mp (hpost.mem_iff.mp hi) with hnew | hstay
  · have houts := supply_pos hnew hp
    rw [supply_created] at houts
    have hins : 0 < inputUnits p l.policy tx := positive_input
      (step.conserved p.tokenName) (step.no_mint inv.launched p.tokenName) houts
    obtain ⟨q, hmem, hq⟩ := Nat.sum_pos_iff_exists_pos.mp hins
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
    have hold := inv.custody j (step.input_mem hj) hq
    have haddr := congrArg (·.addressCredential) hold.address
    obtain ⟨raw, r, _, hw, ha⟩ := step.spending j hj (haddr.trans inv.script)
    obtain ⟨ix, o, ho, hkeep⟩ := update_preserves_state inv.script hold hw ha
      step.validMint (no_burn_of_surviving_state inv step (supply_pos hi hp))
    have hchosen := step.output_mem (created_mem (tx := tx) ho)
    have hasset : nftUnits p l.policy o = nftUnits p l.policy j.txInInfoResolved := by
      unfold nftUnits
      rw [hkeep.assets, hold.assets]
    have eq := (unique_holder hcap hi hp hchosen (by
      change 0 < nftUnits p l.policy o
      rw [hasset]
      exact hq)).1
    rw [eq]
    exact hkeep
  · exact inv.custody i (hpre.mem_iff.mpr (List.mem_append_right _ hstay)) hp

/-- Every prefix has at most one unit. Any surviving holder has the full
launch address, the original non-ADA value and a well-formed inline datum. -/
theorem History.invariant (h : History p l start after) : Invariant p l start after := by
  induction h with
  | launch hzero hl hout hval step => exact (launch_invariant hzero hl hout hval step).1
  | next _ step ih => exact ih.preserved step

/-- SET-019 to SET-020. If the script spends a live NFT holder, the ledger
delivers an inline, decodable datum with both pending fields or neither.
The consumer need not be accepted. No producer or output index is supplied. -/
theorem History.holder_datum (past : History p l start before)
    {ctx : ScriptContext} {ref : TxOutRef} {raw : Option Datum} {own : TxOut}
    (hinputs : ctx.scriptContextTxInfo.txInfoInputs ⊆ before)
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref raw)
    (hv : Contexts.validScriptInfo ctx = true)
    (hown : ownInputOf ctx = some own) (hnft : 0 < nftUnits p l.policy own) :
    ∃ d, raw = some (datumData d) ∧ spendDatumOf ctx = some d ∧ WellFormed d := by
  obtain ⟨_, i, hi, _, hw, hd⟩ := valid_spend_input hsi hv
  rw [hown] at hw
  cases hw
  obtain ⟨d, hdatum, hpair⟩ := (past.invariant.custody i (hinputs hi) hnft).datum
  have he := hd _ hdatum
  exact ⟨d, he, by simp [spendDatumOf, hsi, he, datumOfData_datumData], hpair⟩

/-! ## Burn of an instance launched in this history -/

private theorem retirement_balance {a b : Nat} {z : Int}
    (h : (a : Int) = (b : Int) + z) (hcap : b ≤ 1) (hburn : z < 0) :
    b = 1 ∧ a = 0 ∧ z = -1 := by omega

/-- A zero supply stays zero in every later ledger step. -/
theorem History.zero_preserved (past : History p l start before)
    (step : Later p l before tx after) (hzero : supply p l.policy before = 0) :
    supply p l.policy after = 0 := by
  have hn : supply p l.policy after ≤ supply p l.policy before :=
    step.nonincreasing past.invariant.launched p.tokenName
  omega

/-- SET-018. The burn transaction spends the unique live output from
this history with Close and applier authorization. Supply drops from
one to zero. Neither custody nor an input supply bound is assumed. -/
theorem burn_from_launch (past : History p l start before)
    (step : Later p l before tx after)
    (hburn : (valueOf l.policy p.tokenName tx.txInfoMint : Int) < 0) :
    supply p l.policy before = 1 ∧ supply p l.policy after = 0 ∧
    valueOf l.policy p.tokenName tx.txInfoMint = -1 ∧
    ∃ i ∈ tx.txInfoInputs, i ∈ before ∧ nftUnits p l.policy i.txInInfoResolved = 1 ∧
      (∀ j ∈ before, 0 < nftUnits p l.policy j.txInInfoResolved → j = i) ∧
      AtLaunchAddress start i.txInInfoResolved ∧
      (findRedeemer (.Spending i.txInInfoOutRef) tx.txInfoRedeemers).bind spendRedeemerOfData =
        some .close ∧ AuthorizedBy p.applyAuth tx := by
  have inv := past.invariant
  have hcap : InputSupplyBound p l.policy tx :=
    Nat.le_trans (step.input_bound p.tokenName) inv.cap
  have hcon : NftConserved p l.policy tx := step.conserved p.tokenName
  obtain ⟨hbefore, hafter, hdelta⟩ :=
    retirement_balance (step.balance p.tokenName) inv.cap hburn
  have hone := (retirement_balance hcon hcap hburn).1
  have hin : 0 < inputUnits p l.policy tx := by omega
  obtain ⟨q, hmem, hq⟩ := Nat.sum_pos_iff_exists_pos.mp hin
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
  have hold := step.input_mem hi
  have hloc := inv.custody i hold hq
  have huniq : ∀ j ∈ before, 0 < nftUnits p l.policy j.txInInfoResolved → j = i :=
    fun j hj hp => (unique_holder inv.cap hj hp hold hq).1
  have hcustody : LiveCustody p l.policy i.txInInfoOutRef tx := by
    intro j hj hp
    rw [huniq j (step.input_mem hj) hp, hloc.address]
    exact ⟨rfl, inv.script⟩
  obtain ⟨_, hr, ha⟩ := burn_requires_authorized_close hburn step.spending hcap hcon hcustody
  exact ⟨hbefore, hafter, hdelta, i, hi, hold,
    (unique_holder inv.cap hold hq hold hq).2, huniq, hloc, hr, ha⟩

end Formal.Settings.Properties.Ledger
