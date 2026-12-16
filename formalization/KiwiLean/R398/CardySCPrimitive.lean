import KiwiLean.R398.CardySCBranches
import KiwiLean.R398.CardyArcDerivative
import KiwiLean.R398.CardyRadialLimit

/-!
# Uniformly controlled primitive for separated prevertices

Of the three chord distances to the prevertices, at most one can be
smaller than 1/8. This yields a uniform bound at the singular exponent,
with no dependence on the specific prevertices.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

structure Separated (b c : ℝ) : Prop where
  start : 1/2 ≤ b
  middle : b + 1/2 ≤ c
  finish : c + 1/2 ≤ 2*π

variable {b c : ℝ}

theorem Separated.left (h : Separated b c) : 0 < b := by linarith [h.start]
theorem Separated.order (h : Separated b c) : b < c := by linarith [h.middle]
theorem Separated.right (h : Separated b c) : c < 2*π := by linarith [h.finish]

theorem chord_gap {x y : ℝ} (lo : x + 1/2 ≤ y) (hi : y + 1/2 ≤ x + 2*π) :
    1/4 ≤ dist (direction x) (direction y) := by
  rcases le_total (y-x) π with h|h
  · have l := lower (show |x-y| ≤ π by rw [abs_le];constructor <;> linarith)
    linarith only [lo,l,neg_le_abs (x-y)]
  · have l := lower (show |x+2*π-y| ≤ π by rw [abs_le];constructor <;> linarith)
    rw [periodic x] at l
    linarith only [hi,l,le_abs_self (x+2*π-y)]

theorem radial_le (z : ℂ) (x : ℝ) : 1-‖z‖ ≤ dist z (direction x) := by
  have cmp := norm_sub_norm_le (direction x) z
  rw [unit,← dist_eq_norm,dist_comm] at cmp
  exact cmp

theorem prod_bound {a x y z : ℝ} (ap : 0 ≤ a)
    (ax : a ≤ x) (ay : a ≤ y) (az : a ≤ z)
    (xy : 1/4 ≤ x+y) (xz : 1/4 ≤ x+z) (yz : 1/4 ≤ y+z) :
    a ≤ 64*(x*y*z) := by
  by_cases u : x < 1/8
  · have p := mul_le_mul (mul_le_mul ax (by linarith : 1/8 ≤ y) (by norm_num) (ap.trans ax))
      (by linarith : 1/8 ≤ z) (by norm_num) (mul_nonneg (ap.trans ax) (ap.trans ay))
    linarith only [p]
  by_cases v : y < 1/8
  · have p := mul_le_mul (mul_le_mul (not_lt.mp u) ay ap (ap.trans ax))
      (by linarith : 1/8 ≤ z) (by norm_num) (mul_nonneg (ap.trans ax) (ap.trans ay))
    linarith only [p]
  have p := mul_le_mul (mul_le_mul (not_lt.mp u) (not_lt.mp v) (by norm_num) (ap.trans ax))
    az ap (mul_nonneg (ap.trans ax) (ap.trans ay))
  linarith only [p]

theorem Separated.growth (h : Separated b c) : Growth (integrand b c) 16 := by
  refine ⟨by norm_num,?_⟩
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  have dp := sub_pos.mpr hz
  have gap {p q : ℝ} (x : p+1/2 ≤ q) (y : q+1/2 ≤ p+2*π) :
      1/4 ≤ dist z (direction p) + dist z (direction q) :=
    (chord_gap x y).trans (dist_triangle_left _ _ z)
  have vs := prod_bound dp.le (radial_le z 0) (radial_le z b) (radial_le z c)
    (gap (by linarith [h.start]) (by linarith [h.order,h.finish]))
    (gap (by linarith [h.start,h.order]) (by linarith [h.finish]))
    (gap h.middle (by linarith [h.left,h.finish]))
  have pos := mul_pos (mul_pos (dp.trans_le (radial_le z 0)) (dp.trans_le (radial_le z b)))
    (dp.trans_le (radial_le z c))
  rw [integrand,norm_mul,norm_mul,mul_pow,mul_pow,limb_cube,limb_cube,limb_cube,
    ← mul_inv,← mul_inv,← mul_pow,← mul_pow,inv_mul_le_iff₀ (pow_pos pos 2)]
  exact (pow_le_pow_left₀ dp.le vs 2).trans_eq (by ring)

structure Primitive (b c : ℝ) (P : ℂ → ℂ) : Prop where
  cont : ContinuousOn P (closedBall 0 1)
  diff : ∀ z ∈ ball (0:ℂ) 1, HasDerivAt P (integrand b c z) z
  radial : ∀ z ∈ closedBall (0:ℂ) 1, ∀ s ∈ Ioc (0:ℝ) 1, dist (P (shrink z s)) (P z) ≤ 48*s

theorem Separated.primitive (h : Separated b c) : ∃ P, Primitive b c P := by
  obtain ⟨F,df⟩ := (integrand_diff b c).isExactOn_ball
  refine ⟨extend F,h.growth.continuous df,fun _ hz => extend_deriv df hz,?_⟩
  intro z hz s hs
  simpa only [show (3:ℝ)*16=48 by norm_num] using h.growth.radial_bound df hz hs

theorem Primitive.slope {P : ℂ → ℂ} (h : Primitive b c P) {t : ℝ}
    (n₀ : direction t ≠ direction 0) (n₁ : direction t ≠ direction b)
    (n₂ : direction t ≠ direction c) :
    HasDerivAt (fun s => P (direction s))
      (integrand b c (direction t) * (direction t * Complex.I)) t := by
  obtain ⟨r,rp,reg⟩ := integrand_near (unit t).le n₀ n₁ n₂
  exact boundary_slope h.cont h.diff rp reg

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
