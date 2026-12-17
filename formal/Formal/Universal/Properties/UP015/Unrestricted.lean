import Blaster

/-! For a policy that permits every order, the baseline is true by definition
and the forbidden condition is contradictory. Require a complete Lean proof of
each reduction before using Blaster to report the result. -/

namespace Formal.Universal.Properties.UP015

macro "orderBaseline" : tactic =>
  `(tactic| (
    refine (iff_true_intro ?_).2 ?_
    · intro p _ _
      rfl
    blaster))

macro "orderForbidden" : tactic =>
  `(tactic| (
    refine (iff_true_intro ?_).2 ?_
    · intro p _ _ _ _ forbidden
      cases forbidden
    blaster))

macro "orderForbiddenWitness" : tactic =>
  `(tactic| (
    refine (iff_false_intro ?_).2 ?_
    · rintro ⟨p, _, _, _, _, _, forbidden⟩
      cases forbidden
    blaster))

end Formal.Universal.Properties.UP015
