import KiwiLean.R398.PeelScenePower
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# A cubic parametrization at the prevertices

The natural Schwarz–Christoffel derivative has an inverse two-thirds
singularity. Parametrizing the radial depth as t³ makes the derivative
along every radius uniformly bounded, including at the singular marks.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def shrink (z : ℂ) (t : ℝ) : ℂ := ((1-t^3:ℝ):ℂ)*z

theorem shrink_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (shrink z) (-(3:ℂ)*((t:ℂ)^2)*z) t := by
  have h := ((((hasDerivAt_id' t).pow 3).const_sub 1).ofReal_comp.mul_const z)
  convert h using 1
  · rfl
  · norm_num

theorem shrink_depth {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) : t^3 ≤ 1 - ‖shrink z t‖ := by
  rw [mem_closedBall,dist_zero_right] at hz
  have nn := sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2 (n := 3))
  rw [shrink,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn]
  linarith only [mul_le_mul_of_nonneg_left hz nn]

theorem shrink_inside {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) : shrink z t ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right]
  exact sub_pos.mp ((pow_pos ht.1 3).trans_le (shrink_depth hz ht))

structure Growth (d : ℂ → ℂ) (K : ℝ) : Prop where
  positive : 0 < K
  bound : ∀ z ∈ ball (0:ℂ) 1, ‖d z‖^3 * (1-‖z‖)^2 ≤ K^3

variable {d F : ℂ → ℂ} {K : ℝ}

theorem Growth.shrunk (grow : Growth d K) {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : ‖d (shrink z t)‖ * t^2 ≤ K := by
  have cmp := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_pos ht.1 3).le (shrink_depth hz ht) 2)
    (pow_nonneg (norm_nonneg (d (shrink z t))) 3)
  have cap : (‖d (shrink z t)‖ * t^2)^3 ≤ K^3 := by
    refine le_trans ?_ (cmp.trans (grow.bound _ (shrink_inside hz ht)))
    exact le_of_eq (by ring)
  by_contra! h
  exact cap.not_gt (pow_lt_pow_left₀ h grow.positive.le (by norm_num))

theorem Growth.radial (grow : Growth d K) (df : ∀ z ∈ ball (0:ℂ) 1, HasDerivAt F (d z) z)
    {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) {s t : ℝ}
    (hs : s ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1) :
    dist (F (shrink z t)) (F (shrink z s)) ≤ 3*K*|t-s| := by
  have reg (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :=
    (df _ (shrink_inside hz hx)).comp x (shrink_deriv z x)
  have cap (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : ‖deriv (F ∘ shrink z) x‖ ≤ 3*K := by
    rw [(reg x hx).deriv,norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,
      norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
    have le := mul_le_mul_of_nonneg_right (grow.shrunk hz hx) (norm_nonneg z)
    rw [mem_closedBall,dist_zero_right] at hz
    linarith only [le,mul_le_mul_of_nonneg_left hz grow.positive.le]
  rw [dist_eq_norm,← Real.norm_eq_abs]
  exact (convex_Ioc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (reg x hx).differentiableAt) cap hs ht

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
