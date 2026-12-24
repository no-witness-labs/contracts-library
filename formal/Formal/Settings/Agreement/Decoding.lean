import Blaster
import Formal.Settings.Common
import Formal.Settings.TxBuilder

/-!
# Settings: spending data decoding (SET-020)

The action-specific transaction builders encode typed datums and redeemers.
Here the spending context carries raw data. The proofs use the same pinned
spend handler, fixed parameters and evaluator limit as the action proofs.
-/

set_option autoImplicit false

namespace Formal.Settings.Agreement.Decoding

open PlutusCore.Data (Data)
open CardanoLedgerApi.IsData.Class (IsData toTerm)
open CardanoLedgerApi.V3 (ScriptContext TxInfo TxOutRef Datum Redeemer)
open Formal.Common (validatorAccepts validatorRejects)
open Formal.Settings.Spec
open Formal.Settings.Script (spendValidator)
open Formal.Settings.TxBuilder (Agrees fixedParams)

variable {ctx : ScriptContext} {ref : TxOutRef}

/-- Expose the two decoder inputs and leave the transaction and reference
opaque to the symbolic proof. -/
private theorem spend_encoding (info : TxInfo) (r : Redeemer) (ref : TxOutRef)
    (raw : Option Datum) :
    IsData.toData (⟨info, r, .SpendingScript ref raw⟩ : ScriptContext) =
      .Constr 0 [IsData.toData info, r, .Constr 1 [IsData.toData ref, IsData.toData raw]] := rfl

/-- A spending redeemer that fails to decode is rejected, regardless of
the spending datum and the rest of the transaction. -/
theorem reject_bad_redeemer {raw : Option Datum}
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref raw)
    (hr : spendRedeemerOf ctx = none) :
    validatorRejects ctx spendValidator := by
  rcases ctx with ⟨info, r, si⟩
  change si = _ at hsi
  change spendRedeemerOfData r = none at hr
  subst si
  unfold validatorRejects validatorAccepts toTerm
  rw [spend_encoding]
  generalize IsData.toData info = tx
  generalize IsData.toData ref = refData
  clear info ref
  -- A constructor can carry zero fields, one index or at least two fields.
  cases r with
  | Constr tag fields =>
    rcases fields with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp [spendRedeemerOfData] at hr
      blaster (gen-cex: 0)
    · cases x <;> simp [spendRedeemerOfData] at hr
      all_goals blaster (gen-cex: 0)
    · clear hr
      blaster (gen-cex: 0)
  | _ =>
    clear hr
    blaster (gen-cex: 0)

/-- Propose and Apply require a datum. Close has a separate spending rule. -/
theorem reject_missing_update_datum {r : SpendRedeemer} (hupdate : r ≠ .close)
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref none)
    (hr : ctx.scriptContextRedeemer = spendRedeemerData r) :
    validatorRejects ctx spendValidator := by
  rcases ctx with ⟨info, rd, si⟩
  change si = _ at hsi
  change rd = _ at hr
  subst si rd
  unfold validatorRejects validatorAccepts toTerm
  rw [spend_encoding]
  generalize IsData.toData info = tx
  generalize IsData.toData ref = refData
  clear info ref
  cases r <;> simp at hupdate
  all_goals blaster (gen-cex: 0)

/-- Propose and Apply reject datums outside the constructor form. -/
theorem reject_nonconstructor_update_datum {d : Datum} {r : SpendRedeemer}
    (hupdate : r ≠ .close)
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref (some d))
    (hr : ctx.scriptContextRedeemer = spendRedeemerData r)
    (hd : ∀ tag fields, d ≠ .Constr tag fields) : validatorRejects ctx spendValidator := by
  rcases ctx with ⟨info, rd, si⟩
  change si = _ at hsi
  change rd = _ at hr
  subst si rd
  unfold validatorRejects validatorAccepts toTerm
  rw [spend_encoding]
  generalize IsData.toData info = tx
  generalize IsData.toData ref = refData
  clear info ref
  cases d
  · exact False.elim (hd _ _ rfl)
  all_goals clear hd
  all_goals cases r <;> simp at hupdate
  all_goals blaster (gen-cex: 0)

end Formal.Settings.Agreement.Decoding
