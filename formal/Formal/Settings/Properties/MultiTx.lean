import CardanoLedgerApi.V3
import Formal.Settings.Spec
import Formal.Settings.Common
import Formal.Settings.Properties.Mint
import Formal.Settings.Properties.Propose
import Formal.Settings.Properties.Apply

/-!
# Settings: properties across transactions

What holds over a chain of spends of the Settings UTxO, where each spend uses the
continuation of the spend before it. Stated for `Spec.specAccepts`, for chains of
any length, and proved in plain Lean, without Blaster.

## Main theorems

- `nft_stays_at_launch_address`: from a launch, every Settings
  UTxO in the chain has the full address of the launch output, and holds only the
  NFT and ADA.
- `datum_always_wellformed`: from a launch, every datum in the chain is well
  formed.
- `live_output_wellformed`: the launch output and every continuation have a
  well-formed datum, even if no later step spends that output.
- `apply_uses_latest_proposal`: an apply installs the value of the
  propose just before it, at or after its deadline.

The section "Lemmas" has the steps of the proofs.

## Assumptions

Two facts about the ledger enter as assumptions, not as proofs (`Links`,
`LaunchLinks`): each spend uses the continuation of the transaction before it, and
the datum that a spend receives is the inline datum of the output that it spends.

## NFT supply

A chain follows one UTxO, so it cannot show that no other transaction mints a
second NFT. `Mint.reject_mint_no_seed` shows that a launch must spend the seed.
With the ledger fact "an input is spent only once", no second launch is possible.
A proof of unique supply requires a ledger model with NFT conservation.
-/

namespace Formal.Settings.Properties.MultiTx

open PlutusCore.Data (Data)
open CardanoLedgerApi.V1.Value (Value lovelaceOf withoutLovelace)
open CardanoLedgerApi.V3
open Formal.Settings.Spec
open Formal.Settings.Common

variable {p : Params}

/-! ## Definitions -/

/-- One spend of the Settings UTxO: the script context, the spent UTxO, its datum,
and the redeemer. -/
structure Step where
  ctx : ScriptContext
  own : TxOut
  d   : SettingsDatum
  r   : SpendRedeemer

/-- The spec accepts the step, and `own`, `d` and `r` are its spent UTxO, datum and
redeemer. -/
def Step.Accepted (p : Params) (s : Step) : Prop :=
  specAccepts p s.ctx = true ∧ ownInputOf s.ctx = some s.own ∧
    spendDatumOf s.ctx = some s.d ∧ spendRedeemerOf s.ctx = some s.r

/-- The continuation of a step: the output at `out_ix` for `Propose` and `Apply`.
`Close` has none. -/
def Step.cont (s : Step) : Option TxOut :=
  match s.r with
  | .propose i => outputAt s.ctx.scriptContextTxInfo.txInfoOutputs i
  | .apply i   => outputAt s.ctx.scriptContextTxInfo.txInfoOutputs i
  | .close     => none

/-- Ledger facts: `s'` spends the continuation of `s`, and the datum of `s'` is
the inline datum of that output. -/
def Links (s s' : Step) : Prop :=
  s.cont = some s'.own ∧ s'.own.txOutDatum = .OutputDatum (datumData s'.d)

/-- Each step spends the continuation of the step before it. -/
def Linked : List Step → Prop
  | [] => True
  | [_] => True
  | s :: s' :: rest => Links s s' ∧ Linked (s' :: rest)

/-- A chain of accepted steps, each spending the continuation of the one before. -/
def Chain (p : Params) (steps : List Step) : Prop :=
  Linked steps ∧ ∀ s ∈ steps, s.Accepted p

/-- A launch: the mint context, the own policy, and the index of the Settings
output. -/
structure Launch where
  ctx    : ScriptContext
  policy : CurrencySymbol
  outIx  : Int

/-- The spec accepts the launch. -/
def Launch.Accepted (p : Params) (l : Launch) : Prop :=
  specAccepts p l.ctx = true ∧ l.ctx.scriptContextScriptInfo = .MintingScript l.policy ∧
    mintRedeemerOf l.ctx = some (.mint l.outIx)

/-- Ledger facts: `s` spends the Settings output of the launch `l`, and the datum of
`s` is the inline datum of that output. -/
def LaunchLinks (l : Launch) (s : Step) : Prop :=
  outputAt l.ctx.scriptContextTxInfo.txInfoOutputs l.outIx = some s.own ∧
    s.own.txOutDatum = .OutputDatum (datumData s.d)

/-- A datum is well formed when `next` and `next_apply` are both present or both
absent. -/
def WellFormed (d : SettingsDatum) : Prop :=
  d.next.isSome = d.nextApply.isSome

/-! ## Lemmas -/

/-! ### One link -/

section Link
variable {s s' : Step}

/-- A step with a continuation is a `Propose` or an `Apply`. -/
theorem link_cases (hl : Links s s') :
    (∃ i, s.r = .propose i) ∨ (∃ i, s.r = .apply i) := by
  cases hr : s.r with
  | propose i => exact Or.inl ⟨i, rfl⟩
  | apply i => exact Or.inr ⟨i, rfl⟩
  | close =>
    have hc := hl.1
    simp [Step.cont, hr] at hc

/-- Each continuation preserves the full address, the non-ADA value and at least
the lovelace of the spent output. -/
theorem link_continuation (hs : s.Accepted p) (hl : Links s s') :
    s'.own.txOutAddress = s.own.txOutAddress ∧
    withoutLovelace s'.own.txOutValue = withoutLovelace s.own.txOutValue ∧
    lovelaceOf s.own.txOutValue ≤ lovelaceOf s'.own.txOutValue := by
  obtain ⟨hacc, hown, hd, hr⟩ := hs
  have hc := hl.1
  rcases link_cases hl with ⟨i, hri⟩ | ⟨i, hri⟩
  · rw [hri] at hr
    simp only [Step.cont, hri] at hc
    obtain ⟨o, _, ho, haddr, _, _, assets, ada⟩ :=
      Propose.propose_requires_continuation hown hd hr hacc
    rw [hc] at ho; cases ho
    exact ⟨haddr, assets, ada⟩
  · rw [hri] at hr
    simp only [Step.cont, hri] at hc
    obtain ⟨o, _, ho, haddr, _, _, assets, ada⟩ :=
      Apply.apply_requires_continuation hown hd hr hacc
    rw [hc] at ho; cases ho
    exact ⟨haddr, assets, ada⟩

/-- After a propose, the next datum keeps `current` and has a new pending pair. -/
theorem link_propose {i : Int} (hs : s.Accepted p) (hri : s.r = .propose i)
    (hl : Links s s') :
    ∃ upper n t, upperOf s.ctx.scriptContextTxInfo = some upper ∧
      s'.d = ⟨s.d.current, some n, some t⟩ ∧ upper + p.applyDelay ≤ t ∧
      n ≠ s.d.current ∧ p.validateDatum n = true := by
  obtain ⟨hacc, hown, hd, hr⟩ := hs
  obtain ⟨hc, hdat⟩ := hl
  rw [hri] at hr
  simp only [Step.cont, hri] at hc
  obtain ⟨upper, n, t, o, hupper, ho, hod, hdelay, hv, hne⟩ :=
    Propose.propose_writes_pending hown hd hr hacc
  rw [hc] at ho; cases ho
  rw [hdat] at hod
  injection hod with hod
  exact ⟨upper, n, t, hupper, datumData_inj hod, hdelay, hne, hv⟩

/-- After an apply, the next datum is `(next, None, None)`, where `next` is the
pending value of the spent datum. -/
theorem link_apply {i : Int} (hs : s.Accepted p) (hri : s.r = .apply i)
    (hl : Links s s') :
    ∃ n, s.d.next = some n ∧ s'.d = ⟨n, none, none⟩ := by
  obtain ⟨hacc, hown, hd, hr⟩ := hs
  obtain ⟨hc, hdat⟩ := hl
  rw [hri] at hr
  simp only [Step.cont, hri] at hc
  obtain ⟨n, o, hn, ho, hod, _⟩ := Apply.apply_promotes_next hown hd hr hacc
  rw [hc] at ho; cases ho
  rw [hdat] at hod
  injection hod with hod
  exact ⟨n, hn, datumData_inj hod⟩

/-- The next datum is well formed. -/
theorem link_wellformed (hs : s.Accepted p) (hl : Links s s') : WellFormed s'.d := by
  rcases link_cases hl with ⟨i, hri⟩ | ⟨i, hri⟩
  · obtain ⟨_, _, _, _, hd', _⟩ := link_propose hs hri hl
    simp [WellFormed, hd']
  · obtain ⟨n, _, hd'⟩ := link_apply hs hri hl
    simp [WellFormed, hd']

end Link

/-! ### Chains -/

theorem scriptHashOf_eq_of_address {o o' : TxOut} (h : o.txOutAddress = o'.txOutAddress) :
    scriptHashOf o = scriptHashOf o' := by
  unfold scriptHashOf
  rw [h]

/-- Every Settings UTxO in a chain has the full address of the first. -/
theorem chain_address_fixed {s₀ : Step} {rest : List Step} (h : Chain p (s₀ :: rest)) :
    ∀ s ∈ s₀ :: rest, s.own.txOutAddress = s₀.own.txOutAddress := by
  induction rest generalizing s₀ with
  | nil => intro s hs; simp at hs; rw [hs]
  | cons s₁ rest ih =>
    obtain ⟨hchain, hacc⟩ := h
    have h₁ := (link_continuation (hacc s₀ (by simp)) hchain.1).1
    have ih' := ih ⟨hchain.2, fun s hs => hacc s (by simp [hs])⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · rfl
    · rw [ih' s hs, h₁]

/-- Every step preserves the initial non-ADA assets and at least the initial lovelace. -/
theorem chain_preserves_value {s₀ : Step} {rest : List Step} (h : Chain p (s₀ :: rest)) :
    ∀ s ∈ s₀ :: rest,
      withoutLovelace s.own.txOutValue = withoutLovelace s₀.own.txOutValue ∧
      lovelaceOf s₀.own.txOutValue ≤ lovelaceOf s.own.txOutValue := by
  induction rest generalizing s₀ with
  | nil => simp
  | cons s₁ rest ih =>
    obtain ⟨hchain, hacc⟩ := h
    obtain ⟨_, assets, ada⟩ := link_continuation (hacc s₀ (by simp)) hchain.1
    have ih' := ih ⟨hchain.2, fun s hs => hacc s (by simp [hs])⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨rfl, Int.le_refl _⟩
    · obtain ⟨assets', ada'⟩ := ih' s hs
      exact ⟨assets'.trans assets, Int.le_trans ada ada'⟩

/-- The NFT check filters out ADA, including the leading entry removed by `withoutLovelace`. -/
private theorem nft_without_lovelace (policy : ScriptHash) (name : TokenName) (v : Value) :
    holdsOnlyNft policy name (withoutLovelace v) = holdsOnlyNft policy name v := by
  unfold withoutLovelace
  split
  · simp [holdsOnlyNft]
  · rfl

/-- A chain preserves the NFT-only condition established at launch. -/
theorem chain_holds_nft {s₀ : Step} {rest : List Step} (h : Chain p (s₀ :: rest))
    {policy : ScriptHash} (hnft : holdsOnlyNft policy p.tokenName s₀.own.txOutValue = true) :
    ∀ s ∈ s₀ :: rest, holdsOnlyNft policy p.tokenName s.own.txOutValue = true := by
  intro s hs
  rw [← nft_without_lovelace, (chain_preserves_value h s hs).1, nft_without_lovelace]
  exact hnft

/-- Every datum after the first is well formed. -/
theorem chain_wellformed {s₀ : Step} {rest : List Step} (h : Chain p (s₀ :: rest)) :
    ∀ s ∈ rest, WellFormed s.d := by
  induction rest generalizing s₀ with
  | nil => intro s hs; simp at hs
  | cons s₁ rest ih =>
    obtain ⟨hchain, hacc⟩ := h
    have ih' := ih ⟨hchain.2, fun s hs => hacc s (by simp [hs])⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact link_wellformed (hacc s₀ (by simp)) hchain.1
    · exact ih' s hs

/-! ### The launch -/

/-- The first Settings UTxO after a launch is at the script, holds only the NFT and
ADA, and has no pending pair. -/
theorem launch_output {l : Launch} {s₀ : Step} (hl : l.Accepted p) (hlink : LaunchLinks l s₀) :
    s₀.own.txOutAddress.addressCredential = .ScriptCredential l.policy ∧
    holdsOnlyNft l.policy p.tokenName s₀.own.txOutValue = true ∧
    s₀.d.next = none ∧ s₀.d.nextApply = none := by
  obtain ⟨hacc, hsi, hr⟩ := hl
  obtain ⟨ho, hdat⟩ := hlink
  obtain ⟨o, c, ho', haddr, hnft, _, hod, _⟩ := Mint.mint_requires_output hsi hr hacc
  rw [ho] at ho'; cases ho'
  rw [hdat] at hod
  injection hod with hod
  rw [datumData_inj hod]
  exact ⟨haddr, hnft, rfl, rfl⟩

/-! ## Main theorems -/

/-- In a chain that starts from a launch, every Settings UTxO has the full
address of the launch output (staking part too), is at the script of the launch
policy, and holds only the NFT and ADA. -/
theorem nft_stays_at_launch_address {l : Launch} {s₀ : Step} {rest : List Step}
    (hl : l.Accepted p) (hlink : LaunchLinks l s₀) (h : Chain p (s₀ :: rest)) :
    ∀ s ∈ s₀ :: rest,
      s.own.txOutAddress = s₀.own.txOutAddress ∧
      s.own.txOutAddress.addressCredential = .ScriptCredential l.policy ∧
      holdsOnlyNft l.policy p.tokenName s.own.txOutValue = true := by
  obtain ⟨haddr₀, hnft₀, _, _⟩ := launch_output hl hlink
  intro s hs
  have haddr := chain_address_fixed h s hs
  exact ⟨haddr, by rw [haddr]; exact haddr₀, chain_holds_nft h hnft₀ s hs⟩

/-- In a chain that starts from a launch, every datum is well formed: `next` and
`next_apply` are both present or both absent. -/
theorem datum_always_wellformed {l : Launch} {s₀ : Step} {rest : List Step}
    (hl : l.Accepted p) (hlink : LaunchLinks l s₀) (h : Chain p (s₀ :: rest)) :
    ∀ s ∈ s₀ :: rest, WellFormed s.d := by
  obtain ⟨_, _, hn₀, ht₀⟩ := launch_output hl hlink
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · simp [WellFormed, hn₀, ht₀]
  · exact chain_wellformed h s hs

/-- SET-019. Every selected launch or continuation output has a pending
pair or neither field. The output need never be spent by a later step. -/
theorem live_output_wellformed {o : TxOut}
    (hout : (∃ l : Launch, l.Accepted p ∧
      outputAt l.ctx.scriptContextTxInfo.txInfoOutputs l.outIx = some o) ∨
      (∃ s : Step, s.Accepted p ∧ s.cont = some o)) :
    ∃ d : SettingsDatum, o.txOutDatum = .OutputDatum (datumData d) ∧ WellFormed d := by
  rcases hout with ⟨l, hl, ho⟩ | ⟨s, hs, hc⟩
  · obtain ⟨hacc, hsi, hr⟩ := hl
    obtain ⟨_, c, he, _, _, _, hd, _⟩ := Mint.mint_requires_output hsi hr hacc
    rw [ho] at he
    cases he
    exact ⟨⟨c, none, none⟩, hd, rfl⟩
  · obtain ⟨hacc, hown, hd, hr⟩ := hs
    cases hri : s.r with
    | propose i =>
      rw [hri] at hr
      simp only [Step.cont, hri] at hc
      obtain ⟨_, n, t, _, _, he, hdat, _⟩ := Propose.propose_writes_pending hown hd hr hacc
      rw [hc] at he
      cases he
      exact ⟨⟨s.d.current, some n, some t⟩, hdat, rfl⟩
    | apply i =>
      rw [hri] at hr
      simp only [Step.cont, hri] at hc
      obtain ⟨n, _, _, he, hdat, _⟩ := Apply.apply_promotes_next hown hd hr hacc
      rw [hc] at he
      cases he
      exact ⟨⟨n, none, none⟩, hdat, rfl⟩
    | close => simp [Step.cont, hri] at hc

/-- Apply installs the preceding proposal's value at or after its
stored deadline, which is at least the proposal's upper bound plus the delay. -/
theorem apply_uses_latest_proposal {s s' : Step} {j : Int}
    (hs : s.Accepted p) (hs' : s'.Accepted p)
    (hl : Links s s') (hrj : s'.r = .apply j) :
    ∃ i n upper deadline lower o, s.r = .propose i ∧
      upperOf s.ctx.scriptContextTxInfo = some upper ∧
      s'.d.next = some n ∧ s'.d.nextApply = some deadline ∧
      s'.cont = some o ∧ o.txOutDatum = .OutputDatum (datumData ⟨n, none, none⟩) ∧
      nowOf s'.ctx.scriptContextTxInfo = some lower ∧
      upper + p.applyDelay ≤ deadline ∧ deadline ≤ lower := by
  obtain ⟨hacc', hown', hd'', hr'⟩ := hs'
  rw [hrj] at hr'
  rcases link_cases hl with ⟨i, hri⟩ | ⟨i, hri⟩
  · obtain ⟨upper, n, deadline, hupper, hd', hdelay, _, _⟩ := link_propose hs hri hl
    obtain ⟨n', o, hn', ho, hod, _⟩ := Apply.apply_promotes_next hown' hd'' hr' hacc'
    obtain ⟨t, lower, ht, hlower, hle⟩ := Apply.apply_requires_deadline hown' hd'' hr' hacc'
    rw [hd'] at hn' ht
    simp only [Option.some.injEq] at hn' ht
    subst hn'
    subst ht
    refine ⟨i, n, upper, deadline, lower, o, hri, hupper, by simp [hd'], by simp [hd'],
      ?_, hod, hlower, hdelay, hle⟩
    simp only [Step.cont, hrj]
    exact ho
  · obtain ⟨n, _, hd'⟩ := link_apply hs hri hl
    obtain ⟨_, _, hn, _⟩ := Apply.apply_requires_pending hown' hd'' hr' hacc'
    rw [hd'] at hn
    simp at hn

end Formal.Settings.Properties.MultiTx
