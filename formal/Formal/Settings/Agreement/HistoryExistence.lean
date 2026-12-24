import Formal.Settings.Agreement.History

/-!
# Settings: existence of an authorized launch and retirement

A symbolic witness for the premises of the SET-018 history theorem.
We use the existing completeness proofs to derive acceptance. Only the
ledger rules in the history model are claimed, not full ledger admission.
-/

set_option autoImplicit false

namespace Formal.Settings.Agreement.History

open PlutusCore.Data (Data)
open CardanoLedgerApi.V1.Value (valueOf)
open CardanoLedgerApi.V3 (CurrencySymbol TokenName TxOut TxInInfo TxOutRef TxInfo
  Address validTxOutValue adaSymbol lovelaceValue withoutLovelace resolveInput findRedeemer)
open CardanoLedgerApi.V3.Contexts (validMintValue validScriptInfo)
open Formal.Settings.Spec
open Formal.Settings.Common (AuthorizedBy)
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
      l.ctx.scriptContextTxInfo.txInfoInputs.map (·.txInInfoOutRef) = [fixedParams.seedUtxo] ∧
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

end Formal.Settings.Agreement.History
