import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Convexity on negative time from monotone increments.
Integrating the two increment inequalities over a rectangle proves the
adjacent-slope inequality without any continuity assumption. -/
namespace KiwiLean.P4e
open Set MeasureTheory intervalIntegral

theorem convex_of_increasing_differences {q : ℝ → ℝ} (hm : Monotone q)
    (hi : ∀ s t h : ℝ, s ≤ t → 0 ≤ h → t+h ≤ 0 → q (s+h)-q s ≤ q (t+h)-q t) :
    ConvexOn ℝ (Iic 0) q := by
  apply convexOn_of_slope_mono_adjacent (convex_Iic _)
  intro x y z _ hz hxy hyz
  change z ≤ 0 at hz
  have hI (a b : ℝ) : IntervalIntegrable q volume a b := hm.intervalIntegrable
  have hJ (a b c : ℝ) : IntervalIntegrable (fun u ↦ q (u+c)) volume a b :=
    (show Monotone (fun u ↦ q (u+c)) from
      fun _ _ h ↦ hm (add_le_add_left h _)).intervalIntegrable
  have h₁ : (z-y) * (q y-q x) ≤ (∫ u in x..x+(z-y), q (u+(y-x))-q u) := by
    have hab : x ≤ x+(z-y) := by linarith
    have he := integral_mono_on (μ := volume) hab
      (intervalIntegrable_const (c := q y-q x)) ((hJ _ _ (y-x)).sub (hI _ _)) (fun u hu ↦ by
        change q y-q x ≤ q (u+(y-x))-q u
        have h := hi x u (y-x) hu.1 (by linarith) (by linarith [hu.2])
        rwa [add_sub_cancel] at h)
    simpa only [intervalIntegral.integral_const,smul_eq_mul, add_sub_cancel_left] using he
  have h₂ : (∫ u in x..y, q (u+(z-y))-q u) ≤ (y-x)*(q z-q y) := by
    have he := integral_mono_on (μ := volume) hxy.le ((hJ _ _ (z-y)).sub (hI _ _))
      (intervalIntegrable_const (c := q z-q y)) (fun u hu ↦ by
        change q (u+(z-y))-q u ≤ q z-q y
        have h := hi u y (z-y) hu.2 (by linarith) (by linarith)
        rwa [add_sub_cancel] at h)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using he
  have he : (∫ u in x..x+(z-y), q (u+(y-x))-q u) =
      (∫ u in x..y, q (u+(z-y))-q u) := by
    rw [intervalIntegral.integral_sub (hJ _ _ _) (hI _ _),
      intervalIntegral.integral_sub (hJ _ _ _) (hI _ _),
      integral_comp_add_right,integral_comp_add_right,
      show x+(y-x)=y by ring, show x+(z-y)+(y-x)=z by ring,show y+(z-y)=z by ring]
    linarith [integral_add_adjacent_intervals (hI x y) (hI y z),
      integral_add_adjacent_intervals (hI x (x+(z-y))) (hI _ z)]
  rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz),mul_comm (q y-q x),mul_comm (q z-q y)]
  exact h₁.trans (he.le.trans h₂)

#print axioms convex_of_increasing_differences
end KiwiLean.P4e
