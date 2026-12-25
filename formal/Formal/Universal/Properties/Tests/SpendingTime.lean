import Formal.Universal.TxModels.Definitions.TxM023
import Formal.Universal.Properties.UP000.Definition
import Formal.Universal.Properties.UP004.Definition

namespace Formal.Universal.Properties.Tests.SpendingTime

open TxModels TxModels.TxM023

open CardanoLedgerApi.V3 (ScriptContext validScriptContext validTxInfo)
open CardanoLedgerApi.V1.Time (POSIXTimeRange after lowerBound strictUpperBound)
open CardanoLedgerApi.V2 (validTxRange)
open CardanoLedgerApi.IsData.Class (IsData toTerm)
open PlutusCore.ByteString (ByteString)

variable (hash : ByteString) (p : TxM016.Leaves)

theorem sameTerm : toTerm (spend hash ⟨p, none⟩) = toTerm (TxM016.spend hash p) := rfl

theorem preserve {α : Type} (f : ScriptContext → α) :
    f (spend hash ⟨p, none⟩) = f (TxM016.spend hash p) := rfl

theorem endAfter (start : Int) (n : Nat) : start < endAt start n := by
  unfold endAt
  omega

theorem allFinite (stop : Int) (later : p.validFrom < stop) :
    ∃ n, spend hash ⟨p, some n⟩ =
      setWindow (TxM016.spend hash p) p.validFrom stop := by
  refine ⟨(stop - p.validFrom - 1).toNat, ?_⟩
  have eq : endAt p.validFrom (stop - p.validFrom - 1).toNat = stop := by
    unfold endAt
    omega
  simp only [spend, eq]

theorem encoded (start stop : Int) :
    IsData.toData (window start stop) =
      .Constr 0 [.Constr 0 [.Constr 1 [.I start], .Constr 1 []],
                 .Constr 0 [.Constr 1 [.I stop], .Constr 0 []]] := rfl

theorem roundTrip (start stop : Int) :
    IsData.fromData (IsData.toData (window start stop)) = some (window start stop) := rfl

theorem intervalValid (start stop : Int) :
    validTxRange (IsData.toData (window start stop)) = true ↔ start + 2 ≤ stop := by
  change (!(decide (stop < start) || ((start == stop || start == stop - 1) && (!true || !false)))) = true ↔ _
  simp
  omega

theorem baseRange : (TxM016.spend hash p).scriptContextTxInfo.txInfoValidRange =
    IsData.toData (after p.validFrom) := by
  rcases p with ⟨_, _, _, _, _, _, _, _, fee, _, _⟩
  cases fee with
  | none => rfl
  | some pair => cases pair; rfl

theorem proper (n : Nat) :
    validScriptContext (spend hash ⟨p, some (n+1)⟩) =
    validScriptContext (TxM016.spend hash p) := by
  have finite := (intervalValid p.validFrom (endAt p.validFrom (n+1))).2 (by unfold endAt; omega)
  have old : validTxRange (TxM016.spend hash p).scriptContextTxInfo.txInfoValidRange = true := by
    rw [baseRange]; rfl
  unfold validScriptContext validTxInfo
  have rng : validTxRange (spend hash ⟨p, some (n+1)⟩).scriptContextTxInfo.txInfoValidRange = true := finite
  rw [rng, old]
  rfl

theorem tooShort : validScriptContext (spend hash ⟨p, some 0⟩) = false := by
  have rng : validTxRange (spend hash ⟨p, some 0⟩).scriptContextTxInfo.txInfoValidRange = false := by
    apply Bool.eq_false_iff.mpr
    intro valid
    have := (intervalValid p.validFrom (endAt p.validFrom 0)).1 valid
    unfold endAt at this
    omega
  simp only [validScriptContext, validTxInfo, rng, Bool.and_false, Bool.false_and]

variable (valid : ScriptContext → Bool) (accepts rejects : ScriptContext → Prop)

theorem accepted (w : UP000.statement valid accepts (TxM016.spend hash)) :
    UP000.statement valid accepts (spend hash) := by
  obtain ⟨x, v, a⟩ := w
  exact ⟨⟨x, none⟩, v, a⟩

theorem rejected (w : UP004.statement valid rejects (TxM016.spend hash)) :
    UP004.statement valid rejects (spend hash) := by
  obtain ⟨x, v, r⟩ := w
  exact ⟨⟨x, none⟩, v, r⟩

end Formal.Universal.Properties.Tests.SpendingTime
