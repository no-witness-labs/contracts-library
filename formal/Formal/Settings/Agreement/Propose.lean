import Blaster
import CardanoLedgerApi.V3
import Formal.Settings.Spec
import Formal.Settings.Script
import Formal.Settings.TxBuilder

/-!
# Propose: agreement

The compiled spend handler and the spec agree on the `ProposeTx` shape, in the style
of the Linear Vesting proofs: the Settings UTxO, then the inputs of `rest`; fewer
than 2 continuations, each at a script address with no staking part; fewer than
2 signatories.

The Settings UTxO is at the script address of `scriptHash` with no staking part,
and holds ADA and one other token. Every continuation holds ADA and one other
token, has an inline datum (any `Data`) and no reference script. `out_ix`, the
validity range, all hashes, amounts, policies and names, and the rest of the
transaction are arbitrary. The proofs split the upper bound of the validity range,
which Propose reads.

The settings values in the Settings datum, `current` and (when present) `next`,
are integers (`Data.I`), as hypotheses. The validator compares the `current`
value with values of the continuation datum. When both sides contain arbitrary
`Data`, Blaster does not finish; with integer settings values, the same test for
Apply finished in about 70 seconds. `next` is restricted as well, to match that
tested setting; Propose does not read it. The continuation datum stays arbitrary.

The ledger rule `validTxOutValue` is a hypothesis, for the Settings UTxO and for
each output: ADA first and positive, the policies in order, and positive quantities.
-/

set_option autoImplicit false

namespace Formal.Settings.Agreement.Propose

open PlutusCore.Data (Data)
open PlutusCore.Integer (Integer)
open CardanoLedgerApi.IsData.Class (IsData)
open CardanoLedgerApi.V1.Value (CurrencySymbol TokenName)
open CardanoLedgerApi.V3 (POSIXTimeRange PubKeyHash ScriptContext ScriptHash TxInfo TxOutRef
  validTxOutValue)
open Formal.Settings.Spec (SettingsDatum)
open Formal.Settings.Script (spendValidator)
open Formal.Settings.TxBuilder

/-! ## The shapes -/

/-- A propose with continuations at script addresses. -/
structure ProposeTx where
  ownRef        : TxOutRef
  scriptHash    : ScriptHash
  ada           : Integer
  policy        : CurrencySymbol
  name          : TokenName
  qty           : Integer
  datum         : SettingsDatum
  outIx         : Integer
  continuations : List ScriptOut
  range         : POSIXTimeRange
  signatories   : List PubKeyHash
  rest          : TxInfo

def ProposeTx.ownValue (tx : ProposeTx) : List (Data × Data) :=
  [assetEntry "" [("", tx.ada)], assetEntry tx.policy [(tx.name, tx.qty)]]

def ProposeTx.ctx (tx : ProposeTx) : ScriptContext :=
  spendCtx
    { tx.rest with
      txInfoInputs := settingsInput tx.ownRef tx.scriptHash tx.ownValue tx.datum ::
        tx.rest.txInfoInputs
      txInfoOutputs := tx.continuations.map ScriptOut.toTxOut
      txInfoValidRange := IsData.toData tx.range
      txInfoSignatories := tx.signatories }
    tx.ownRef tx.datum (.propose tx.outIx)

/-! ## Agreement: continuations at script addresses -/

/-- `propose_sound`: the Settings UTxO, fewer than 2 continuations at script
addresses, and fewer than 2 signatories. -/
theorem propose_sound (tx : ProposeTx)
    (c : Int) (hC : tx.datum.current = .I c)
    (hN : ∀ x, tx.datum.next = some x → ∃ n : Int, x = .I n)
    (hOut : tx.continuations.length < 2) (hSig : tx.signatories.length < 2)
    (hVal : (validTxOutValue tx.ownValue &&
      tx.continuations.all fun o => validTxOutValue o.value) = true) :
    Sound spendValidator tx.ctx := by
  rcases tx with ⟨ownRef, sh, ada, pol, nm, qty, ⟨cur, next, nextApply⟩, outIx, outs,
    ⟨low, up⟩, sigs, rest⟩
  simp only at hC hN hOut hSig hVal
  subst hC
  rcases next with _ | x
  all_goals try obtain ⟨n, rfl⟩ := hN _ rfl
  all_goals clear hN
  all_goals
    unfold Sound
    rcases up with ⟨_, _ | _⟩ | (_ | _) <;>
    repeat' (first
      | (simp only [List.length_cons, List.length_nil] at hSig hOut; exfalso; omega)
      | (rcases sigs with _ | ⟨_, sigs⟩)
      | (rcases outs with _ | ⟨_, outs⟩))
  all_goals (clear hSig hOut; revert hVal; blaster)

/-- `propose_complete`: the Settings UTxO, fewer than 2 continuations at script
addresses, and fewer than 2 signatories. -/
theorem propose_complete (tx : ProposeTx)
    (c : Int) (hC : tx.datum.current = .I c)
    (hN : ∀ x, tx.datum.next = some x → ∃ n : Int, x = .I n)
    (hOut : tx.continuations.length < 2) (hSig : tx.signatories.length < 2)
    (hVal : (validTxOutValue tx.ownValue &&
      tx.continuations.all fun o => validTxOutValue o.value) = true) :
    Complete spendValidator tx.ctx := by
  rcases tx with ⟨ownRef, sh, ada, pol, nm, qty, ⟨cur, next, nextApply⟩, outIx, outs,
    ⟨low, up⟩, sigs, rest⟩
  simp only at hC hN hOut hSig hVal
  subst hC
  rcases next with _ | x
  all_goals try obtain ⟨n, rfl⟩ := hN _ rfl
  all_goals clear hN
  all_goals
    unfold Complete
    rcases up with ⟨_, _ | _⟩ | (_ | _) <;>
    repeat' (first
      | (simp only [List.length_cons, List.length_nil] at hSig hOut; exfalso; omega)
      | (rcases sigs with _ | ⟨_, sigs⟩)
      | (rcases outs with _ | ⟨_, outs⟩))
  all_goals (clear hSig hOut; revert hVal; blaster)

end Formal.Settings.Agreement.Propose

