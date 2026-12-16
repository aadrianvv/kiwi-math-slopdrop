import KiwiLean.R412.AffineBalance
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# R412 §6, TREE-HOST (10): rerooting a score path

An edge traversed against its original orientation contributes its
length minus its score. This rerooting is used at internal vertices;
terminal prolongations are therefore never traversed backwards.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.SplitTree

variable {V E J : Type*} (T : SplitTree V E) [Fintype E]

/-- Orient the path from x to y and take the score in travel direction. -/
def outward (z : E → ℝ) (x y : V) :=
  ∑ e, if T.side e x = T.side e y then 0
       else if T.side e x then T.cost e - z e else z e

def rootShift (z : E → ℝ) (x : V) :=
  ∑ e, if T.side e x then 2*z e - T.cost e else 0

/-- Rerooting changes the offset but preserves its independence of the leaf. -/
theorem reroot {o : V} (ho : ∀ e, T.side e o = false) (z : E → ℝ) (x : V)
    (leaf : J → V) (i : J) :
    pdist T.metric x (leaf i) - T.radii o leaf z i =
      2*T.outward z x (leaf i) + T.rootShift z x := by
  unfold radii rootScore outward rootShift
  rw [dist_eq,dist_eq,mul_sum,← sum_sub_distrib,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro e _
  change (if T.side e x = T.side e (leaf i) then 0 else T.cost e) -
    ((if T.side e o = T.side e (leaf i) then 0 else T.cost e) - _) = _
  rw [ho]
  cases T.side e x <;> cases T.side e (leaf i) <;> simp
  ring

/-- The first edge contributes exactly its own forward score. -/
theorem outward_first (z : E → ℝ) (e : E) {y : V} (hy : T.side e y = true) :
    T.outward z (T.u e) y = z e + T.outward z (T.v e) y := by
  classical
  let w (x : V) (f : E) := if T.side f x = T.side f y then 0
    else if T.side f x then T.cost f - z f else z f
  change ∑ f, w (T.u e) f = z e + ∑ f, w (T.v e) f
  rw [← sum_erase_add _ _ (mem_univ e),← sum_erase_add _ (w (T.v e)) (mem_univ e)]
  have he : ∑ f ∈ univ.erase e, w (T.u e) f = ∑ f ∈ univ.erase e, w (T.v e) f := by
    refine sum_congr rfl ?_
    intro f hf
    unfold w
    rw [T.other e f (mem_erase.mp hf).1]
  rw [he,add_comm]
  simp [w,T.start,T.finish,hy]

/-- The score on a single edge changes a path sum by at most its
absolute change, regardless of the path orientation. -/
theorem outward_change (z z' : E → ℝ) (x y : V) :
    |T.outward z x y - T.outward z' x y| ≤ ∑ e, |z e - z' e| := by
  unfold outward
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro e _
  split
  · simp
  · split
    · rw [sub_sub_sub_cancel_left,abs_sub_comm]
    · exact le_rfl

end KiwiLean.R412.SplitTree
