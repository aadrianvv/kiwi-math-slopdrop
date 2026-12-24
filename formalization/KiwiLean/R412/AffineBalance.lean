import KiwiLean.R412.StarReconstruction

/-!
# R412 §7: the private edge coefficient

Root the oriented cuts at their common false side. A fixed assignment of
leaf pair and edge gives an affine coordinate, whether or not its leaves
maximize the objective. On the winning event this coordinate agrees with
the actual point. Changing only that edge's score changes the predicted
coordinate by exactly the same amount, even when the point is at a junction.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.SplitTree

variable {V E J : Type*} (T : SplitTree V E) [Fintype E]

/-- Path sum from the root (all cuts false there). -/
def rootScore (z : E → ℝ) (x : V) := ∑ e, if T.side e x then z e else 0

def radii (o : V) (leaf : J → V) (z : E → ℝ) (i : J) :=
  pdist T.metric o (leaf i) - 2 * T.rootScore z (leaf i)

/-- The affine prediction at a fixed pair, measured from u. When a lies
on the v-side, use the balancing equation for b, and conversely. -/
def prediction (leaf : J → V) (e : E) (a b : J) (r : J → ℝ) :=
  if T.side e (leaf a) then
    (pdist T.metric (leaf a) (leaf b) + r b - r a) / 2 - pdist T.metric (T.u e) (leaf b)
  else
    (pdist T.metric (leaf a) (leaf b) + r a - r b) / 2 - pdist T.metric (T.u e) (leaf a)

variable {leaf : J → V} {e : E} {a b : J} {r : J → ℝ} {s : ℝ} {p : V → ℝ}

theorem prediction_eq (h : Balanced T.metric leaf r a b s p)
    (hsep : T.side e (leaf a) ≠ T.side e (leaf b))
    (he : p (T.u e) + p (T.v e) = T.cost e) :
    T.prediction leaf e a b r = p (T.u e) := by
  have hp := T.on_edge_of_sum h.vector he
  have hs := h.score
  unfold pairScore at hs
  unfold prediction
  cases ha : T.side e (leaf a) with
  | false =>
    have hh := congrFun hp (leaf a)
    simp only [onEdge,ha,Bool.false_eq_true,ite_false] at hh ⊢
    linarith [h.at_left]
  | true =>
    have hb : T.side e (leaf b) = false := by
      cases h' : T.side e (leaf b) with
      | false => rfl
      | true => exact False.elim (hsep (ha.trans h'.symm))
    have hh := congrFun hp (leaf b)
    simp only [onEdge,hb,Bool.false_eq_true,ite_false,ite_true] at hh ⊢
    linarith [h.at_right]

variable {z z' : E → ℝ}

theorem rootScore_change (h : ∀ f, f ≠ e → z' f = z f) (x : V) :
    T.rootScore z' x - T.rootScore z x = if T.side e x then z' e - z e else 0 := by
  unfold rootScore
  rw [← sum_sub_distrib,sum_eq_single e]
  · cases T.side e x <;> simp
  · intro f _ hf
    rw [h f hf, sub_self]
  · simp

/-- This is an identity of the two frozen affine predictions, *not*
a conditional assertion about how likely the assignment is to win. -/
theorem prediction_change (o : V)
    (hsep : T.side e (leaf a) ≠ T.side e (leaf b)) (h : ∀ f, f ≠ e → z' f = z f) :
    T.prediction leaf e a b (T.radii o leaf z') -
      T.prediction leaf e a b (T.radii o leaf z) = z' e - z e := by
  have ha := T.rootScore_change h (leaf a)
  have hb := T.rootScore_change h (leaf b)
  unfold prediction radii
  cases h₁ : T.side e (leaf a) <;> cases h₂ : T.side e (leaf b) <;>
    simp only [h₁,h₂,Bool.false_eq_true,ite_true,ite_false,ne_eq,not_true_eq_false] at hsep ha hb ⊢ <;>
    linarith

end KiwiLean.R412.SplitTree
