import Blaster
import Formal.Settings.Common
import Formal.Settings.Agreement.Deadline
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
  -- Split the redeemer by field count before checking the index type.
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

/-- Both sides reject an undecodable spending redeemer. For Propose and Apply,
agreement also covers a missing datum or a datum outside the constructor form.
The constructor cases below use a separate agreement theorem. -/
theorem decoding_agrees {raw : Option Datum}
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref raw)
    (hbad : spendRedeemerOf ctx = none ∨
      (spendRedeemerOf ctx ≠ some .close ∧ ∀ tag fields, raw ≠ some (.Constr tag fields))) :
    Agrees spendValidator ctx := by
  suffices both : validatorRejects ctx spendValidator ∧ specAccepts fixedParams ctx = false by
    exact ⟨fun h => False.elim (both.1 h), fun h => by simp [both.2] at h⟩
  cases hr : spendRedeemerOf ctx with
  | none =>
    exact ⟨reject_bad_redeemer hsi hr, Common.reject_malformed_spend hsi (.inr hr)⟩
  | some r =>
    rw [hr] at hbad
    obtain ⟨hu, hd⟩ := hbad.resolve_left (by simp)
    have hupdate : r ≠ .close := fun e => hu (congrArg some e)
    have enc : ctx.scriptContextRedeemer = spendRedeemerData r := Common.spendRedeemerOfData_eq hr
    cases raw with
    | none =>
      exact ⟨reject_missing_update_datum hupdate hsi enc,
        Common.reject_malformed_spend hsi (.inl (by simp [spendDatumOf, hsi]))⟩
    | some d =>
      have hnc : ∀ tag fields, d ≠ .Constr tag fields :=
        fun tag fields e => hd tag fields (congrArg some e)
      refine ⟨reject_nonconstructor_update_datum hupdate hsi enc hnc,
        Common.reject_malformed_spend hsi (.inl ?_)⟩
      cases d with
      | Constr tag fields => exact False.elim (hnc tag fields rfl)
      | _ => simp [spendDatumOf, hsi, datumOfData]

/-! ## Datum constructor fields -/

/-- Both update actions require a nonempty datum constructor. -/
theorem reject_empty_update_datum {tag : Int} {r : SpendRedeemer}
    (hupdate : r ≠ .close)
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref (some (.Constr tag [])))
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

/-- Apply needs all three fields, even when the pending value is arbitrary. -/
theorem reject_short_apply_datum {tag outIx : Int} {fields : List Data}
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref (some (.Constr tag fields)))
    (hr : ctx.scriptContextRedeemer = spendRedeemerData (.apply outIx))
    (hlen : fields.length < 3) : validatorRejects ctx spendValidator := by
  cases fields with
  | nil => exact reject_empty_update_datum (r := .apply outIx) (by simp) hsi hr
  | cons c fields =>
    rcases ctx with ⟨info, rd, si⟩
    change si = _ at hsi
    change rd = _ at hr
    subst si rd
    unfold validatorRejects validatorAccepts toTerm
    rw [spend_encoding]
    generalize IsData.toData info = tx
    generalize IsData.toData ref = refData
    clear info ref
    rcases fields with _ | ⟨n, _ | ⟨a, rest⟩⟩
    · blaster (gen-cex: 0)
    · cases n <;> blaster (gen-cex: 0)
    · simp only [List.length_cons] at hlen
      omega

/-- The pending value on Apply must be a constructor with a payload. -/
theorem reject_missing_pending_payload {tag outIx : Int} {c n : Data} {rest : List Data}
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref (some (.Constr tag (c :: n :: rest))))
    (hr : ctx.scriptContextRedeemer = spendRedeemerData (.apply outIx))
    (hempty : ∀ t x xs, n ≠ .Constr t (x :: xs)) :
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
  rcases n with ⟨t, _ | ⟨x, xs⟩⟩ | _ | _ | _ | _
  case Constr.cons => exact False.elim (hempty t x xs rfl)
  all_goals clear hempty
  all_goals blaster (gen-cex: 0)

/-- Apply requires the Some tag on both pending fields. This check does
not constrain the deadline payload or exclude trailing fields. -/
theorem reject_bad_apply_options {tag outIx t : Int} {c x a : Data} {xs rest : List Data}
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref
      (some (.Constr tag (c :: .Constr t (x :: xs) :: a :: rest))))
    (hr : ctx.scriptContextRedeemer = spendRedeemerData (.apply outIx))
    (hbad : t ≠ 0 ∨ ∀ ys, a ≠ .Constr 0 ys) :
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
  by_cases ht : t = 0
  · subst t
    have hnc := hbad.resolve_left (by simp)
    clear hbad
    cases a with
    | Constr u ys =>
      have hu : u ≠ 0 := fun e => hnc ys (by rw [e])
      clear hnc
      blaster (gen-cex: 0)
    | _ =>
      clear hnc
      blaster (gen-cex: 0)
  · clear hbad
    blaster (gen-cex: 0)

/-- The pending value carries a payload and both options have the Some tag.
The lengths of the three field lists remain unrestricted beyond this prefix. -/
def ApplyOptionFields (fields : List Data) : Prop :=
  ∃ c x xs ys rest, fields = c :: .Constr 0 (x :: xs) :: .Constr 0 ys :: rest

/-- Every accepted Apply with a constructor datum has the required option
fields, for arbitrary transaction information and output index. -/
theorem apply_requires_option_fields {tag outIx : Int} {fields : List Data}
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref (some (.Constr tag fields)))
    (hr : spendRedeemerOf ctx = some (.apply outIx))
    (ha : validatorAccepts ctx spendValidator) : ApplyOptionFields fields := by
  have enc : ctx.scriptContextRedeemer = spendRedeemerData (.apply outIx) :=
    Common.spendRedeemerOfData_eq hr
  rcases fields with _ | ⟨c, _ | ⟨n, _ | ⟨a, rest⟩⟩⟩
  case cons.cons.cons =>
    have hn : ∃ t x xs, n = .Constr t (x :: xs) := by
      apply Classical.byContradiction
      intro h
      exact reject_missing_pending_payload hsi enc
        (fun t x xs e => h ⟨t, x, xs, e⟩) ha
    obtain ⟨t, x, xs, rfl⟩ := hn
    have ht : t = 0 := by
      apply Classical.byContradiction
      exact fun h => reject_bad_apply_options hsi enc (.inl h) ha
    subst t
    have hd : ∃ ys, a = .Constr 0 ys := by
      apply Classical.byContradiction
      intro h
      exact reject_bad_apply_options hsi enc (.inr (fun ys e => h ⟨ys, e⟩)) ha
    obtain ⟨ys, rfl⟩ := hd
    exact ⟨c, x, xs, ys, rest, rfl⟩
  all_goals exact False.elim (reject_short_apply_datum hsi enc (by simp) ha)

/-- The two Some fields must carry a pending value and an integer deadline.
This still permits a different outer tag or trailing fields at any level. -/
def ApplyPayloads (fields : List Data) : Prop :=
  ∃ c x t xs ys rest, fields = c :: .Constr 0 (x :: xs) :: .Constr 0 (.I t :: ys) :: rest

/-- SET-020. Acceptance by the pinned Apply handler forces a pending value
and an integer deadline without assuming that the input datum decodes. -/
theorem apply_requires_payloads {tag outIx : Int} {fields : List Data}
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref (some (.Constr tag fields)))
    (hr : spendRedeemerOf ctx = some (.apply outIx))
    (ha : validatorAccepts ctx spendValidator) : ApplyPayloads fields := by
  obtain ⟨c, x, xs, ys, rest, rfl⟩ := apply_requires_option_fields hsi hr ha
  have enc : ctx.scriptContextRedeemer = spendRedeemerData (.apply outIx) :=
    Common.spendRedeemerOfData_eq hr
  have hd : ∃ t ts, ys = Data.I t :: ts := by
    apply Classical.byContradiction
    intro h
    exact Deadline.reject_bad_deadline hsi enc (fun t ts e => h ⟨t, ts, e⟩) ha
  obtain ⟨t, ts, rfl⟩ := hd
  exact ⟨c, x, t, xs, ts, rest, rfl⟩

/-- Field checks for SET-020. Close has no datum obligation. -/
def MissingUpdateField (r : SpendRedeemer) (fields : List Data) : Prop :=
  match r with
  | .propose _ => fields = []
  | .apply _ => ¬ ApplyPayloads fields
  | .close => False

/-- SET-020. Both sides reject undecodable constructors that fail the
required field checks above. A decoded idle datum belongs to the separate pending
pair rule for Apply. -/
theorem constructor_agrees {tag : Int} {fields : List Data} {r : SpendRedeemer}
    (hsi : ctx.scriptContextScriptInfo = .SpendingScript ref (some (.Constr tag fields)))
    (hr : spendRedeemerOf ctx = some r)
    (hd : datumOfData (.Constr tag fields) = none)
    (hmissing : MissingUpdateField r fields) :
    Agrees spendValidator ctx := by
  have hmodel : specAccepts fixedParams ctx = false :=
    Common.reject_malformed_spend hsi (.inl (by simpa [spendDatumOf, hsi] using hd))
  have enc : ctx.scriptContextRedeemer = spendRedeemerData r := Common.spendRedeemerOfData_eq hr
  have hcompiled : validatorRejects ctx spendValidator := by
    cases r with
    | close => simp [MissingUpdateField] at hmissing
    | propose i =>
      cases fields with
      | nil => exact reject_empty_update_datum (r := .propose i) (by simp) hsi enc
      | cons => simp [MissingUpdateField] at hmissing
    | apply i =>
      exact fun ha => hmissing (apply_requires_payloads hsi hr ha)
  exact ⟨fun h => False.elim (hcompiled h), fun h => by simp [hmodel] at h⟩

end Formal.Settings.Agreement.Decoding
