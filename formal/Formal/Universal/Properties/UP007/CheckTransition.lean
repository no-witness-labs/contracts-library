import Formal.Universal.Properties.UP007.SignedTransition
import Formal.Universal.Properties.UP013.VestingRange.Guard

namespace Formal.Universal.Properties.UP007.SignedTransition

open PlutusCore.UPLC.Term (Program)
open TxModels

/-- A quick probe only. The proof checks the complete program for all inputs,
    including malformed data and an arbitrary signer list. -/
def probe (prog : Program) : Bool :=
  let seed := TxM016.candidates[0]'(by decide)
  let sample := {seed with datum := .Constr 0 [.B "", .List [], .I 1]}
  let offset := fun m =>
    let ctx := TxM016.spend "sample" {sample with redeemer := Mode.red m}
    SignerLoop.search 1024 0 (SignerLoop.init prog ctx) == some (m.offset + 52 + 103)
  offset .progress && offset .finish

open Lean Elab Tactic Meta in
/-- Every proposed offset is checked by definitional equality on the supplied
    program. A failed attempt must leave the original statement available. -/
elab "checkSignedTransition " prog:term : tactic => do
  let before ← saveState
  let fits ← tryTactic <| Term.withoutErrToSorry <| withoutRecover do
    evalTactic (← `(tactic| have : probe $prog = true := by native_decide))
    unless (← getUnsolvedGoals).length == 1 do throwError "unfinished signer probe"
  before.restore
  unless fits do
    throwError "no matching signer loop"
  evalTactic (← `(tactic|
    (constructor
     · intro f red dat a os bad
       cases red with
       | Constr tag fields =>
         cases tag with
         | negSucc _ => rfl
         | ofNat i =>
           match i, fields with
           | 0, [] => exact False.elim (bad ⟨.progress, rfl⟩)
           | 1, [] => exact False.elim (bad ⟨.finish, rfl⟩)
           | 0, _ :: _ | 1, _ :: _ | _ + 2, _ => rfl
       | Map _ | List _ | I _ | B _ => rfl
     · intro f m dat a os bad
       cases m <;> vesting_guard_refl
       all_goals
         cases dat with
         | Constr tag fields =>
           rcases fields with _ | ⟨first, _ | ⟨w, _ | ⟨x, rest⟩⟩⟩
           · rfl
           · rfl
           · rfl
           · cases x with
             | I n =>
               cases first with
               | B k => exact False.elim (bad ⟨tag, k, w, n, rest, rfl⟩)
               | Constr _ _ | List _ | Map _ | I _ =>
                 cases flag : decide (0 < n) <;> vesting_guard flag <;> rfl
             | Constr _ _ | List _ | Map _ | B _ => rfl
         | Map _ | List _ | I _ | B _ => rfl
     · rintro f ⟨m, tag, k, w, n, rest⟩ a os
       cases m <;> exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩,
         rfl, by intro; rfl, rfl, rfl, rfl, rfl, rfl⟩
     · rintro f ⟨m, tag, k, w, n, rest⟩ a os mode bad
       dsimp only at mode bad
       subst m
       cases w
       case List xs => exact False.elim (bad xs rfl)
       all_goals rfl
     · rintro f ⟨m, tag, k, w, n, rest⟩ a os mode xs shape
       dsimp only at mode shape
       subst m w
       exact ⟨rfl, rfl, rfl⟩
     · rintro f ⟨m, tag, k, w, n, rest⟩ a os mode bad
       dsimp only at mode bad
       subst m
       cases w with
       | List xs => cases xs with
         | nil => exact False.elim (bad rfl)
         | cons _ _ => rfl
       | Constr _ _ | Map _ | B _ | I _ => rfl
     · rintro f ⟨m, tag, k, w, n, rest⟩ a os mode shape
       dsimp only at mode shape
       subst m w
       exact ⟨rfl, rfl, rfl, by intro b; cases b <;> rfl⟩)))

end Formal.Universal.Properties.UP007.SignedTransition
