import Formal.Universal.Properties.UP001.Purposes
import Formal.Universal.TxModels.Definitions.TxM001
import Formal.Universal.TxModels.Definitions.TxM002
import Formal.Universal.TxModels.Definitions.TxM003
import Formal.Universal.TxModels.Definitions.TxM004
import Formal.Universal.TxModels.Definitions.TxM005
import Formal.Universal.TxModels.Definitions.TxM006

namespace Formal.Universal.Properties.UP001.Tests.SharedPurposes

open CardanoLedgerApi.V3 (TxInfo ScriptContext ScriptInfo)
open PlutusCore.Data (Data)
open Formal.Universal.Workflow (Purpose)
open Formal.Universal.TxModels

/-- Inputs to the six historical model IDs. -/
def Legacy : Purpose → Type
  | .spend => EverySpend
  | .mint => EveryMint
  | .withdraw => EveryWithdraw
  | .publish => EveryPublish
  | .vote => EveryVote
  | .propose => EveryPropose

def legacyCtx : (p : Purpose) → Legacy p → Data → ScriptContext
  | .spend => EverySpend.ctx
  | .mint => EveryMint.ctx
  | .withdraw => EveryWithdraw.ctx
  | .publish => EveryPublish.ctx
  | .vote => EveryVote.ctx
  | .propose => EveryPropose.ctx

def fromLegacy : (p : Purpose) → Legacy p → TxInfo × TxM017.Payload p
  | .spend, t => (t.txInfo, t.ref, t.datum)
  | .mint, t => (t.txInfo, t.policy)
  | .withdraw, t => (t.txInfo, t.cred)
  | .publish, t => (t.txInfo, t.idx, t.cert)
  | .vote, t => (t.txInfo, t.voter)
  | .propose, t => (t.txInfo, t.idx, t.proposal)

def toLegacy : (p : Purpose) → TxInfo × TxM017.Payload p → Legacy p
  | .spend, t => ⟨t.1, t.2.1, t.2.2⟩
  | .mint, t => ⟨t.1, t.2⟩
  | .withdraw, t => ⟨t.1, t.2⟩
  | .publish, t => ⟨t.1, t.2.1, t.2.2⟩
  | .vote, t => ⟨t.1, t.2⟩
  | .propose, t => ⟨t.1, t.2.1, t.2.2⟩

theorem to_from (p : Purpose) (t : Legacy p) : toLegacy p (fromLegacy p t) = t := by
  cases p <;> rfl

theorem from_to (p : Purpose) (t : TxInfo × TxM017.Payload p) : fromLegacy p (toLegacy p t) = t := by
  cases p <;> rfl

theorem ctx_fromLegacy (p : Purpose) (t : Legacy p) (r : Data) :
    TxM017.ctx p (fromLegacy p t) r = legacyCtx p t r := by cases p <;> rfl

theorem ctx_toLegacy (p : Purpose) (t : TxInfo × TxM017.Payload p) (r : Data) :
    legacyCtx p (toLegacy p t) r = TxM017.ctx p t r := by cases p <;> rfl

/-- Equality of complete context images transfers the statement for any acceptance predicate. -/
theorem slice_iff (p : Purpose) (accepts : ScriptContext → Prop) :
    statement accepts (TxM017.ctx p) ↔ statement accepts (legacyCtx p) := by
  constructor
  · intro h r t
    rw [← ctx_fromLegacy p t r]
    exact h r (fromLegacy p t)
  · intro h r t
    rw [← ctx_toLegacy p t r]
    exact h r (toLegacy p t)

/-- Every declaration set selects the conjunction of the corresponding old obligations. -/
theorem undeclared_iff_legacy (declared : Array Purpose) (accepts : ScriptContext → Prop) :
    undeclared declared accepts TxM017.ctx ↔
      (declared.contains .spend = false → statement accepts EverySpend.ctx) ∧
      (declared.contains .mint = false → statement accepts EveryMint.ctx) ∧
      (declared.contains .withdraw = false → statement accepts EveryWithdraw.ctx) ∧
      (declared.contains .publish = false → statement accepts EveryPublish.ctx) ∧
      (declared.contains .vote = false → statement accepts EveryVote.ctx) ∧
      (declared.contains .propose = false → statement accepts EveryPropose.ctx) := by
  constructor
  · intro h
    exact ⟨fun ha => (slice_iff .spend accepts).mp (h _ ha),
           fun ha => (slice_iff .mint accepts).mp (h _ ha),
           fun ha => (slice_iff .withdraw accepts).mp (h _ ha),
           fun ha => (slice_iff .publish accepts).mp (h _ ha),
           fun ha => (slice_iff .vote accepts).mp (h _ ha),
           fun ha => (slice_iff .propose accepts).mp (h _ ha)⟩
  · rintro ⟨hs, hm, hw, hc, hv, hp⟩ p ha
    apply (slice_iff p accepts).mpr
    cases p <;> first | exact hs ha | exact hm ha | exact hw ha | exact hc ha | exact hv ha | exact hp ha

private def kind : ScriptInfo → Purpose
  | .SpendingScript .. => .spend
  | .MintingScript .. => .mint
  | .RewardingScript .. => .withdraw
  | .CertifyingScript .. => .publish
  | .VotingScript .. => .vote
  | .ProposingScript .. => .propose

private theorem kind_ctx (p : Purpose) (t : TxInfo × TxM017.Payload p) (r : Data) :
    kind (TxM017.ctx p t r).scriptContextScriptInfo = p := by cases p <;> rfl

/-- The selected branches cover precisely the ledger contexts with an undeclared purpose. -/
theorem undeclared_iff_contexts (declared : Array Purpose) (accepts : ScriptContext → Prop) :
    undeclared declared accepts TxM017.ctx ↔
      ∀ c : ScriptContext, declared.contains (kind c.scriptContextScriptInfo) = false → ¬ accepts c := by
  constructor
  · intro h c
    rcases c with ⟨tx, r, info⟩
    cases info with
    | SpendingScript ref datum => exact fun he => h .spend he r (tx, ref, datum)
    | MintingScript policy => exact fun he => h .mint he r (tx, policy)
    | RewardingScript cred => exact fun he => h .withdraw he r (tx, cred)
    | CertifyingScript idx cert => exact fun he => h .publish he r (tx, idx, cert)
    | VotingScript voter => exact fun he => h .vote he r (tx, voter)
    | ProposingScript idx proposal => exact fun he => h .propose he r (tx, idx, proposal)
  · intro h p he r t
    exact h (TxM017.ctx p t r) (by rw [kind_ctx]; exact he)

end Formal.Universal.Properties.UP001.Tests.SharedPurposes
