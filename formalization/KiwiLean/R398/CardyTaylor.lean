import KiwiLean.R398.CardyPatch

/-!
# Cubic error of the tip-only move and the first-order mark error
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section

theorem scalar_taylor {f g h : ℝ → ℝ} {w L : ℝ} (lp : 0 ≤ L)
    (df : ∀ t ∈ uIcc 0 w, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ uIcc 0 w, HasDerivAt g (h t) t)
    (lip : ∀ t ∈ uIcc 0 w, |h t - h 0| ≤ L * |t|) :
    |f w - f 0 - g 0 * w - h 0 * w^2/2| ≤ L * |w|^3 := by
  let r (t : ℝ) := g t - g 0 - h 0 * t
  let q (t : ℝ) := f t - f 0 - g 0 * t - h 0 * t^2/2
  have dt (t : ℝ) (ht : t ∈ uIcc (0:ℝ) w) : |t| ≤ |w| := by
    simpa using abs_sub_left_of_mem_uIcc ht
  have dr (t : ℝ) (ht : t ∈ uIcc (0:ℝ) w) : HasDerivAt r (h t-h 0) t := by
    apply (((dg t ht).sub_const (g 0)).sub ((hasDerivAt_id' t).const_mul (h 0))).congr_deriv
    ring
  have dq (t : ℝ) (ht : t ∈ uIcc (0:ℝ) w) : HasDerivAt q (r t) t := by
    have d := hasDerivAt_id' t
    apply ((((df t ht).sub_const (f 0)).sub (d.const_mul (g 0))).sub
      (((d.pow 2).const_mul (h 0)).div_const 2)).congr_deriv
    unfold r
    ring
  have hs (t : ℝ) (ht : t ∈ uIcc (0:ℝ) w) : ‖h t-h 0‖ ≤ L*|w| :=
    (lip t ht).trans (mul_le_mul_of_nonneg_left (dt t ht) lp)
  have rs (t : ℝ) (ht : t ∈ uIcc (0:ℝ) w) : ‖r t‖ ≤ L*|w|^2 := by
    have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (dr x hx).hasDerivWithinAt) hs (convex_uIcc 0 w) left_mem_uIcc ht
    rw [show r 0 = 0 by simp [r],sub_zero,sub_zero,Real.norm_eq_abs t] at b
    rw [sq,← mul_assoc]
    exact b.trans (mul_le_mul_of_nonneg_left (dt t ht) (by positivity))
  have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (dq x hx).hasDerivWithinAt) rs (convex_uIcc 0 w) left_mem_uIcc right_mem_uIcc
  rw [show q 0 = 0 by simp [q],sub_zero,sub_zero,Real.norm_eq_abs w,mul_assoc,← pow_succ] at b
  exact b

namespace Patch

variable {p z : Triple} {r L : ℝ} (H : Patch p r L)
include H

theorem tip_error {w : ℝ} (seg : ∀ t ∈ uIcc (0:ℝ) w, shift z t ∈ closedBall p r) :
    |Phi (shift z w) - Phi z - a z*w - curvature z*w^2/2| ≤ L*|w|^3 := by
  have h := scalar_taylor (f := Phi ∘ shift z) (g := a ∘ shift z) (h := curvature ∘ shift z)
    (w := w) (zero_le_one.trans H.one)
    (fun t ht => shift_Phi (H.inside (seg t ht))) (fun t ht => shift_a (H.inside (seg t ht)))
    (by
      intro t ht
      have l := H.tip _ (seg t ht) _ (seg 0 left_mem_uIcc)
      simpa only [Function.comp_apply,shift_zero,shift_norm] using l)
  simpa only [Function.comp_apply,shift_zero] using h

theorem mark_error {x y : Triple} {d : ℝ} (sub : closedBall z d ⊆ closedBall p r)
    (hx : x ∈ closedBall z d) (hy : y ∈ closedBall z d) :
    |Phi y - Phi x - fderiv ℝ Phi z (y-x)| ≤ L*d*‖y-x‖ := by
  have hz : z ∈ closedBall p r := sub (mem_closedBall_self
    ((dist_nonneg : 0 ≤ dist x z).trans (mem_closedBall.mp hx)))
  have f (t : Triple) (ht : t ∈ closedBall z d) :
      HasFDerivWithinAt Phi (fderiv ℝ Phi t) (closedBall z d) t :=
    ((Phi_smooth (H.inside (sub ht))).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have b (t : Triple) (ht : t ∈ closedBall z d) :
      ‖fderiv ℝ Phi t - fderiv ℝ Phi z‖ ≤ L*d := by
    apply (H.differential _ (sub ht) _ hz).trans
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp ht) (zero_le_one.trans H.one)
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' f b (convex_closedBall z d) hx hy

end Patch

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
