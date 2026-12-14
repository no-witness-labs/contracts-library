import CardanoLedgerApi.V3
import Formal.Settings.Spec
import Formal.Settings.Common
import Formal.Settings.Mint
import Formal.Settings.Propose
import Formal.Settings.Apply

/-!
# Settings: properties across transactions

What holds over a chain of spends of the Settings UTxO, where each spend uses the
continuation of the spend before it. Stated for `Spec.specAccepts`, for chains of
any length, and proved in plain Lean, without Blaster.

## Main theorems (one for each property)

- `nft_stays_at_launch_address` (`spec.md` I3, §6.a): from a launch, every Settings
  UTxO in the chain has the full address of the launch output, and holds only the
  NFT and ADA.
- `datum_always_wellformed` (I5): from a launch, every datum in the chain is well
  formed.
- `apply_uses_latest_proposal` (I4, I7, §5.b): an apply installs the value of the
  propose just before it, at or after its deadline.

The section "Lemmas" has the steps of the proofs.

## Assumptions

Two facts about the ledger enter as assumptions, not as proofs (`Links`,
`LaunchLinks`): each spend uses the continuation of the transaction before it, and
the datum that a spend receives is the inline datum of the output that it spends.

## Not here: I2 ("at most one Settings NFT can ever exist")

A chain follows one UTxO, so it cannot show that no other transaction mints a
second NFT. `Mint.reject_mint_no_seed` shows that a launch must spend the seed.
With the ledger fact "an input is spent only once", no second launch is possible.
A full proof of I2 needs a ledger model with NFT conservation. This is to be
decided.
-/

namespace Formal.Settings.MultiTx

open PlutusCore.Data (Data)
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
absent (§4.a, I5). -/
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

/-- The next Settings UTxO has the full address of the spent one, and holds only the
NFT (under the script hash of the spent one) and ADA. -/
theorem link_continuation (hs : s.Accepted p) (hl : Links s s') :
    s'.own.txOutAddress = s.own.txOutAddress ∧
    ∃ sh, scriptHashOf s.own = some sh ∧
      holdsOnlyNft sh p.tokenName s'.own.txOutValue = true := by
  obtain ⟨hacc, hown, hd, hr⟩ := hs
  have hc := hl.1
  rcases link_cases hl with ⟨i, hri⟩ | ⟨i, hri⟩
  · rw [hri] at hr
    simp only [Step.cont, hri] at hc
    obtain ⟨o, _, sh, ho, haddr, _, _, hsh, hnft⟩ :=
      Propose.propose_requires_continuation hown hd hr hacc
    rw [hc] at ho; cases ho
    exact ⟨haddr, sh, hsh, hnft⟩
  · rw [hri] at hr
    simp only [Step.cont, hri] at hc
    obtain ⟨o, _, sh, ho, haddr, _, _, hsh, hnft⟩ :=
      Apply.apply_requires_continuation hown hd hr hacc
    rw [hc] at ho; cases ho
    exact ⟨haddr, sh, hsh, hnft⟩

/-- After a propose, the next datum keeps `current` and has a new pending pair. -/
theorem link_propose {i : Int} (hs : s.Accepted p) (hri : s.r = .propose i)
    (hl : Links s s') :
    ∃ now n, nowOf s.ctx.scriptContextTxInfo = some now ∧
      s'.d = ⟨s.d.current, some n, some (now + p.applyDelay)⟩ ∧
      n ≠ s.d.current ∧ p.validateDatum n = true := by
  obtain ⟨hacc, hown, hd, hr⟩ := hs
  obtain ⟨hc, hdat⟩ := hl
  rw [hri] at hr
  simp only [Step.cont, hri] at hc
  obtain ⟨now, n, o, hnow, ho, hod, hv, hne⟩ :=
    Propose.propose_writes_pending hown hd hr hacc
  rw [hc] at ho; cases ho
  rw [hdat] at hod
  injection hod with hod
  exact ⟨now, n, hnow, datumData_inj hod, hne, hv⟩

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
  · obtain ⟨now, n, _, hd', _, _⟩ := link_propose hs hri hl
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

/-- Every Settings UTxO after the first holds only the NFT (under the script hash of
the first) and ADA. -/
theorem chain_holds_nft {s₀ : Step} {rest : List Step} (h : Chain p (s₀ :: rest)) :
    ∀ s ∈ rest, ∃ sh, scriptHashOf s₀.own = some sh ∧
      holdsOnlyNft sh p.tokenName s.own.txOutValue = true := by
  induction rest generalizing s₀ with
  | nil => intro s hs; simp at hs
  | cons s₁ rest ih =>
    have haddr := chain_address_fixed h s₁ (by simp)
    obtain ⟨hchain, hacc⟩ := h
    have ih' := ih ⟨hchain.2, fun s hs => hacc s (by simp [hs])⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact (link_continuation (hacc s₀ (by simp)) hchain.1).2
    · rw [← scriptHashOf_eq_of_address haddr]
      exact ih' s hs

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

/-- I3, §6.a: in a chain that starts from a launch, every Settings UTxO has the full
address of the launch output (staking part too), is at the script of the launch
policy, and holds only the NFT and ADA. -/
theorem nft_stays_at_launch_address {l : Launch} {s₀ : Step} {rest : List Step}
    (hl : l.Accepted p) (hlink : LaunchLinks l s₀) (h : Chain p (s₀ :: rest)) :
    ∀ s ∈ s₀ :: rest,
      s.own.txOutAddress = s₀.own.txOutAddress ∧
      s.own.txOutAddress.addressCredential = .ScriptCredential l.policy ∧
      holdsOnlyNft l.policy p.tokenName s.own.txOutValue = true := by
  obtain ⟨haddr₀, hnft₀, _, _⟩ := launch_output hl hlink
  have hsh₀ : scriptHashOf s₀.own = some l.policy := by simp [scriptHashOf, haddr₀]
  intro s hs
  have haddr := chain_address_fixed h s hs
  refine ⟨haddr, by rw [haddr]; exact haddr₀, ?_⟩
  rcases List.mem_cons.mp hs with rfl | hs
  · exact hnft₀
  · obtain ⟨sh, hsh, hnft⟩ := chain_holds_nft h s hs
    rw [hsh₀] at hsh; cases hsh
    exact hnft

/-- I5: in a chain that starts from a launch, every datum is well formed: `next` and
`next_apply` are both present or both absent. -/
theorem datum_always_wellformed {l : Launch} {s₀ : Step} {rest : List Step}
    (hl : l.Accepted p) (hlink : LaunchLinks l s₀) (h : Chain p (s₀ :: rest)) :
    ∀ s ∈ s₀ :: rest, WellFormed s.d := by
  obtain ⟨_, _, hn₀, ht₀⟩ := launch_output hl hlink
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · simp [WellFormed, hn₀, ht₀]
  · exact chain_wellformed h s hs

/-- I4, I7, §5.b: when an apply spends the continuation of a step, that step is a
propose (the latest proposal). The apply installs the value of that propose, and
its validity lower bound is at or after `now + apply_delay` of the propose. -/
theorem apply_uses_latest_proposal {s s' : Step} {j : Int}
    (hs : s.Accepted p) (hs' : s'.Accepted p)
    (hl : Links s s') (hrj : s'.r = .apply j) :
    ∃ i n now now' o, s.r = .propose i ∧
      nowOf s.ctx.scriptContextTxInfo = some now ∧
      s'.d.next = some n ∧
      s'.cont = some o ∧ o.txOutDatum = .OutputDatum (datumData ⟨n, none, none⟩) ∧
      nowOf s'.ctx.scriptContextTxInfo = some now' ∧ now + p.applyDelay ≤ now' := by
  obtain ⟨hacc', hown', hd'', hr'⟩ := hs'
  rw [hrj] at hr'
  rcases link_cases hl with ⟨i, hri⟩ | ⟨i, hri⟩
  · obtain ⟨now, n, hnow, hd', _, _⟩ := link_propose hs hri hl
    obtain ⟨n', o, hn', ho, hod, _⟩ := Apply.apply_promotes_next hown' hd'' hr' hacc'
    obtain ⟨t, now', ht, hnow', hle⟩ := Apply.apply_requires_deadline hown' hd'' hr' hacc'
    rw [hd'] at hn' ht
    simp only [Option.some.injEq] at hn' ht
    subst hn'
    subst ht
    refine ⟨i, n, now, now', o, hri, hnow, by simp [hd'], ?_, hod, hnow', hle⟩
    simp only [Step.cont, hrj]
    exact ho
  · obtain ⟨n, _, hd'⟩ := link_apply hs hri hl
    obtain ⟨_, _, hn, _⟩ := Apply.apply_requires_pending hown' hd'' hr' hacc'
    rw [hd'] at hn
    simp at hn

end Formal.Settings.MultiTx
