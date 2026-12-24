import Formal.Settings.Agreement.History

/-!
# Settings: existence of an authorized launch and retirement

A symbolic witness for the premises of the SET-018 history theorem.
The existing completeness proofs give acceptance of the three script
purposes. The witness covers the ledger premises in the history model.
Full ledger admission is outside its scope.
-/

set_option autoImplicit false

namespace Formal.Settings.Agreement.History

open PlutusCore.Data (Data)
open CardanoLedgerApi.V1.Value (valueOf)
open CardanoLedgerApi.V3 (CurrencySymbol TokenName TxOut TxInInfo TxOutRef TxInfo
  Address validTxOutValue adaSymbol lovelaceValue withoutLovelace resolveInput findRedeemer)
open CardanoLedgerApi.V3.Contexts (validMintValue validScriptInfo)
open Formal.Settings.Spec
open Formal.Settings.TxBuilder
open Formal.Settings.Properties.MultiTx (Launch)
open Formal.Settings.Properties.Ledger

private theorem single_mint_valid {policy : CurrencySymbol} {q : Int}
    (hpolicy : adaSymbol < policy) (hq : q ≠ 0) :
    validMintValue [assetEntry policy [(fixedParams.tokenName, q)]] = true := by
  simp [validMintValue, validMintValue.validCurrencySymbol, validMintValue.validMintTokens,
    assetEntry, hpolicy, hq]

private theorem output_valid {policy : CurrencySymbol} {ada : Int}
    (hpolicy : adaSymbol < policy) (ha : 0 < ada) :
    validTxOutValue [assetEntry "" [("", ada)], assetEntry policy [(fixedParams.tokenName, 1)]] =
      true := by
  simp [validTxOutValue, validTxOutValue.validCurrencySymbol, validTxOutValue.validTokens,
    assetEntry, ha]
  exact hpolicy

private theorem one_token_units {policy : CurrencySymbol} {ada : Int} {o : TxOut}
    (hval : o.txOutValue =
      [assetEntry "" [("", ada)], assetEntry policy [(fixedParams.tokenName, 1)]])
    (name : TokenName) :
    nftUnits {fixedParams with tokenName := name} policy o =
      if name = fixedParams.tokenName then 1 else 0 := by
  unfold nftUnits
  rw [hval]
  by_cases hn : name = fixedParams.tokenName <;>
    simp [withoutLovelace, assetEntry, valueOf, valueOf.visit, valueOf.find_token, hn]

private theorem ada_only_units {ada : Int} {o : TxOut} (ho : o.txOutValue = lovelaceValue ada)
    (policy : CurrencySymbol) (name : TokenName) :
    nftUnits {fixedParams with tokenName := name} policy o = 0 := by
  unfold nftUnits
  rw [ho]
  rfl

private theorem minted_singleton (policy : CurrencySymbol) (q : Int) :
    mintedUnder policy [assetEntry policy [(fixedParams.tokenName, q)]] =
      [(Data.B fixedParams.tokenName, Data.I q)] := by
  simp [mintedUnder, assetEntry]

private theorem singleton_step {tx : TxInfo} {i : TxInInfo} {o : TxOut}
    {policy : CurrencySymbol} {q : Int}
    (hpolicy : adaSymbol < policy) (hq : q ≠ 0)
    (hi : tx.txInfoInputs = [i]) (ho : tx.txInfoOutputs = [o])
    (hm : tx.txInfoMint = [assetEntry policy [(fixedParams.tokenName, q)]])
    (hbal : ∀ name, (nftUnits {fixedParams with tokenName := name} policy o : Int) =
      (nftUnits {fixedParams with tokenName := name} policy i.txInInfoResolved : Int) +
        (if name = fixedParams.tokenName then q else 0)) :
    Transition fixedParams policy [i] tx (created tx) := by
  have hv : validMintValue tx.txInfoMint = true := hm.symm ▸ single_mint_valid hpolicy hq
  refine ⟨⟨[], by simp [hi], by simp⟩, hv, ?_⟩
  have hmint : mintedUnder policy tx.txInfoMint = [(Data.B fixedParams.tokenName, Data.I q)] :=
    hm.symm ▸ minted_singleton policy q
  obtain ⟨name, he, hquantity⟩ := singleton_quantity (info := tx) hv hmint
  cases he
  intro n
  simpa [NftConserved, inputUnits, outputUnits, hi, ho, hquantity] using hbal n

/-- A bounded, authorized launch from an ADA-only seed, parameterized by
the policy, setting, amount and transaction metadata. -/
private theorem launch_exists (base : TxInfo) (policy : CurrencySymbol) (current : Data)
    (owner : Address) (ada : Int) (hpolicy : adaSymbol < policy) (ha : 0 < ada) :
    let d : SettingsDatum := ⟨current, none, none⟩
    let o : TokenOut := ⟨⟨.ScriptCredential policy, none⟩, ada, policy, fixedParams.tokenName,
      1, .OutputDatum (datumData d), none⟩
    ∃ l : Launch, l.policy = policy ∧ l.outIx = 0 ∧
      l.ctx.scriptContextTxInfo.txInfoId = base.txInfoId ∧
      l.ctx.scriptContextTxInfo.txInfoInputs =
        [⟨fixedParams.seedUtxo, ⟨owner, lovelaceValue ada, .NoOutputDatum, none⟩⟩] ∧
      CheckedHistory l o.toTxOut [⟨⟨base.txInfoId, 0⟩, o.toTxOut⟩] := by
  intro d o
  obtain ⟨key, hkey⟩ : ∃ k, fixedParams.applyAuth = .PubKeyCredential k := ⟨_, rfl⟩
  let seed : TxInInfo := ⟨fixedParams.seedUtxo, ⟨owner, lovelaceValue ada, .NoOutputDatum, none⟩⟩
  let tx : Mint.MintTx := ⟨policy, 0, [(fixedParams.tokenName, 1)], [seed], [o], [key],
    {base with txInfoRedeemers := [(.Minting policy, mintRedeemerData (.mint 0))]}⟩
  let l : Launch := ⟨tx.ctx, policy, 0⟩
  have hval : validTxOutValue o.value = true := output_valid hpolicy ha
  have hnft : holdsOnlyNft policy fixedParams.tokenName o.value = true := by
    have hne : policy ≠ adaSymbol := fun e =>
      absurd (e ▸ hpolicy) (PlutusCore.ByteString.ByteString.lt_irrefl _)
    simp [holdsOnlyNft, TokenOut.value, o, assetEntry]
    exact hne
  have hacc : specAccepts fixedParams tx.ctx = true := by
    apply Properties.Mint.mint_accepts (policy := policy) (outIx := 0) (i := seed)
      (o := o.toTxOut) (c := current) rfl rfl
    · rw [hkey]
      exact List.mem_cons_self
    · exact minted_singleton policy 1
    · rfl
    · rfl
    · rfl
    · exact hnft
    · rfl
    · rfl
    · rfl
  have hm : validMintValue tx.mint = true := single_mint_valid hpolicy (by decide)
  have hv : (tx.outputs.all fun out => validTxOutValue out.value) = true := by
    simp [tx, hval]
  have bound : 1 < 3 := by decide
  have hcheck : PolicyCheck tx.ctx :=
    .mint tx bound bound bound bound hm hv
      (Mint.mint_complete tx bound bound bound bound hm hv hacc)
  refine ⟨l, rfl, rfl, rfl, rfl, ?_⟩
  have hseed (n : TokenName) :
      nftUnits {fixedParams with tokenName := n} policy seed.txInInfoResolved = 0 :=
    ada_only_units (ada := ada) rfl policy n
  have step : Transition fixedParams policy [seed] tx.ctx.scriptContextTxInfo
      (created tx.ctx.scriptContextTxInfo) := by
    apply singleton_step (q := 1) (o := o.toTxOut) hpolicy (by decide) rfl rfl rfl
    intro n
    rw [hseed, one_token_units (ada := ada) (o := o.toTxOut) rfl n]
    split <;> rfl
  exact CheckedHistory.launch (before := [seed])
    (fun n => by
      simp [supply]
      exact hseed n) hcheck rfl rfl rfl hval step

private theorem resolves_one (r ref : TxOutRef) (o : TxOut) :
    resolveInput r [⟨ref, o⟩] = if ref = r then some ⟨ref, o⟩ else none := by
  change (if ref == r then some (⟨ref, o⟩ : TxInInfo) else none) = _
  simp

private theorem distinct_inputs {inputs : List TxInInfo} {live : TxOutRef} (own : TxOut)
    (hseed : inputs.map (·.txInInfoOutRef) = [fixedParams.seedUtxo])
    (hfresh : live ≠ fixedParams.seedUtxo) :
    ∀ ref, resolveInput ref inputs ≠ none → resolveInput ref [⟨live, own⟩] = none := by
  rcases inputs with _ | ⟨⟨r, o⟩, _ | ⟨_, _⟩⟩ <;> simp at hseed
  subst r
  intro ref h
  by_cases he : fixedParams.seedUtxo = ref
  · subst ref
    simp [resolves_one, hfresh]
  · simp [resolves_one, he] at h

private theorem recorded_close (policy : CurrencySymbol) (ref : TxOutRef) :
    findRedeemer (.Spending ref)
      [(.Minting policy, mintRedeemerData .burn), (.Spending ref, spendRedeemerData .close)] =
      some (spendRedeemerData .close) := by
  change (if (.Spending ref : CardanoLedgerApi.V3.ScriptPurpose) == .Spending ref then
    some (spendRedeemerData .close) else none) = _
  simp

private theorem recorded_burn (policy : CurrencySymbol) (ref : TxOutRef) :
    findRedeemer (.Minting policy)
      [(.Minting policy, mintRedeemerData .burn), (.Spending ref, spendRedeemerData .close)] =
      some (mintRedeemerData .burn) := by
  change (if (.Minting policy : CardanoLedgerApi.V3.ScriptPurpose) == .Minting policy then
    some (mintRedeemerData .burn) else none) = _
  simp

/-- The minting and spending purposes refer to one retirement transaction.
Its input is the output created at index zero of the launch. -/
private theorem retirement_exists (base : TxInfo) (l : Launch) (current : Data)
    (recipient : Address) (ada : Int) (hpolicy : adaSymbol < l.policy)
    (hseed : l.ctx.scriptContextTxInfo.txInfoInputs.map (·.txInInfoOutRef) =
      [fixedParams.seedUtxo])
    (hfresh : l.ctx.scriptContextTxInfo.txInfoId ≠ fixedParams.seedUtxo.txOutRefId) :
    let ref : TxOutRef := ⟨l.ctx.scriptContextTxInfo.txInfoId, 0⟩
    let d : SettingsDatum := ⟨current, none, none⟩
    let o : TokenOut := ⟨⟨.ScriptCredential l.policy, none⟩, ada, l.policy, fixedParams.tokenName,
      1, .OutputDatum (datumData d), none⟩
    ∃ tx, tx.txInfoId = base.txInfoId ∧
      tx.txInfoOutputs = [⟨recipient, lovelaceValue ada, .NoOutputDatum, none⟩] ∧
      CheckedStep l [⟨ref, o.toTxOut⟩] tx (created tx) ∧
      valueOf l.policy fixedParams.tokenName tx.txInfoMint = -1 := by
  intro ref d o
  obtain ⟨key, hkey⟩ : ∃ k, fixedParams.applyAuth = .PubKeyCredential k := ⟨_, rfl⟩
  let refund : TxOut := ⟨recipient, lovelaceValue ada, .NoOutputDatum, none⟩
  let close : Close.CloseTx :=
    ⟨ref, l.policy, o.value, d, [key], [(fixedParams.tokenName, -1)], [], [],
      { base with
        txInfoInputs := []
        txInfoOutputs := [refund]
        txInfoRedeemers := [(.Minting l.policy, mintRedeemerData .burn),
          (.Spending ref, spendRedeemerData .close)] }⟩
  let info := close.ctx.scriptContextTxInfo
  let burn : Burn.BurnTx := ⟨l.policy, close.tokens, [], [], info⟩
  have hmint : validMintValue info.txInfoMint = true := single_mint_valid hpolicy (by decide)
  have hbundle : mintedUnder l.policy info.txInfoMint =
      [(Data.B fixedParams.tokenName, Data.I (-1))] := minted_singleton l.policy (-1)
  have hown : ownInputOf close.ctx = some o.toTxOut := by
    change (resolveInput ref [⟨ref, o.toTxOut⟩]).map (·.txInInfoResolved) = _
    simp [resolves_one]
  have hclose : specAccepts fixedParams close.ctx = true := by
    apply Properties.Close.close_accepts (own := o.toTxOut) (d := d) (sh := l.policy)
      (name := Data.B fixedParams.tokenName) (q := -1) hown
    · exact Common.datumOfData_datumData d
    · rfl
    · rw [hkey]
      exact List.mem_cons_self
    · rfl
    · exact hbundle
    · decide
  have hburn : specAccepts fixedParams burn.ctx = true :=
    Properties.Burn.burn_accepts (policy := l.policy) (name := Data.B fixedParams.tokenName)
      rfl rfl hbundle
  have hsig : 1 < 3 := by decide
  have hother : 0 < 2 := by decide
  have hspend : SpendCheck close.ctx :=
    .close close hsig hsig hother hother hmint
      (Close.close_complete close hsig hsig hother hother hmint hclose)
  have hpolicyCheck : PolicyCheck burn.ctx :=
    .burn burn hsig hother hother hmint
      (Burn.burn_complete burn hsig hother hother hmint hburn)
  have hvalid : validScriptInfo close.ctx = true := by
    have hsi : close.ctx.scriptContextScriptInfo =
        .SpendingScript ref (some (datumData d)) := rfl
    have hresolve : resolveInput ref close.ctx.scriptContextTxInfo.txInfoInputs =
        some ⟨ref, o.toTxOut⟩ := by
      change resolveInput ref [⟨ref, o.toTxOut⟩] = _
      rw [resolves_one, if_pos rfl]
    simp only [validScriptInfo, hsi, hresolve, Bool.and_eq_true]
    refine ⟨beq_iff_eq.mpr (recorded_close l.policy ref), rfl, ?_⟩
    change (datumData d == datumData d) = true
    simp
  obtain ⟨_, he, hq⟩ := singleton_quantity hmint hbundle
  cases he
  refine ⟨info, rfl, rfl, ?_, by simpa using hq fixedParams.tokenName⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply singleton_step (o := refund) (q := -1) hpolicy (by decide) rfl rfl rfl
    intro n
    change (nftUnits _ _ refund : Int) = (nftUnits _ _ o.toTxOut : Int) + _
    rw [ada_only_units (ada := ada) (o := refund) rfl,
      one_token_units (ada := ada) (o := o.toTxOut) rfl]
    split <;> decide
  · apply distinct_inputs (live := ref) o.toTxOut hseed
    exact fun e => hfresh (congrArg TxOutRef.txOutRefId e)
  · intro _
    exact ⟨_, recorded_burn l.policy ref, hpolicyCheck⟩
  · intro i hi _
    change i ∈ [⟨ref, o.toTxOut⟩] at hi
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨some (datumData d), spendRedeemerData .close, hvalid, hown, hspend⟩

/-- SET-018 is non-vacuous in the bounded model. For any current setting,
positive ADA amount and non-ADA policy, the three premises of
`burn_requires_authorized_close` hold together. The two metadata records
supply the transaction IDs and fields outside the checks. The launch ID
must be distinct from the seed's ID. -/
theorem launch_and_retirement_exist (launchBase retireBase : TxInfo)
    (policy : CurrencySymbol) (current : Data) (owner recipient : Address) (ada : Int)
    (hpolicy : adaSymbol < policy) (ha : 0 < ada)
    (hfresh : launchBase.txInfoId ≠ fixedParams.seedUtxo.txOutRefId) :
    ∃ l start before tx,
      l.policy = policy ∧ l.ctx.scriptContextTxInfo.txInfoId = launchBase.txInfoId ∧
      l.ctx.scriptContextTxInfo.txInfoInputs =
        [⟨fixedParams.seedUtxo, ⟨owner, lovelaceValue ada, .NoOutputDatum, none⟩⟩] ∧
      start.txOutDatum = .OutputDatum (datumData ⟨current, none, none⟩) ∧
      start.txOutValue = [assetEntry "" [("", ada)], assetEntry policy [(fixedParams.tokenName, 1)]] ∧
      tx.txInfoId = retireBase.txInfoId ∧
      tx.txInfoOutputs = [⟨recipient, lovelaceValue ada, .NoOutputDatum, none⟩] ∧
      CheckedHistory l start before ∧ CheckedStep l before tx (created tx) ∧
      (valueOf l.policy fixedParams.tokenName tx.txInfoMint : Int) < 0 := by
  obtain ⟨l, hpol, _, hid, hseed, past⟩ :=
    launch_exists launchBase policy current owner ada hpolicy ha
  subst policy
  obtain ⟨tx, htx, hout, step, hburn⟩ := retirement_exists retireBase l current recipient ada
    hpolicy (by rw [hseed]; rfl) (by rw [hid]; exact hfresh)
  rw [hid] at step
  exact ⟨l, _, _, tx, rfl, hid, hseed, rfl, rfl, htx, hout, past, step, by rw [hburn]; decide⟩

end Formal.Settings.Agreement.History
