import KiwiLean.P4b.Complementary
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The strict first variation at H = 1/2, from left slopes of the
complementary comparison. -/
namespace KiwiLean.P4b
open Real Set Filter
open scoped Topology
noncomputable section

def variation (h t : ℝ) : ℝ := deriv (fun s ↦ R s t) h

theorem hurst_deriv {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ R s t) (variation h t) h := by
  apply DifferentiableAt.hasDerivAt
  rcases ht.eq_or_lt with rfl | ht
  · have he : (fun s ↦ R s 0) =ᶠ[𝓝 h] (fun _ ↦ (1:ℝ)) := by
      filter_upwards [lt_mem_nhds hh] with s hs using R_zero hs
    exact (differentiableAt_const (1:ℝ)).congr_of_eventuallyEq he
  have hn := sub_pos.mpr (mode_lt_one ht)
  unfold R mode coeff
  unfold mode at hn
  fun_prop (disch := positivity)

private def weight (t h : ℝ) : ℝ :=
  (2*h)/(2+4*h) * exp (-h*t) * (1-(1+t)*exp (-t))

theorem midpoint_sharp {t : ℝ} (ht : 0 ≤ t) :
    1/8 * exp (-(1/2)*t) * (1-(1+t)*exp (-t)) ≤ variation (1/2) t := by
  let f (h : ℝ) := R h t - R (1-h) t
  have hd := hurst_deriv (by norm_num : (0:ℝ) < 1/2) ht
  have h : HasDerivAt f (2*variation (1/2) t) (1/2) := by
    refine (hd.sub (hd.comp_of_eq (1/2) ((hasDerivAt_id' (1/2:ℝ)).const_sub 1)
      (by norm_num))).congr_deriv ?_
    ring
  have hw : ContinuousAt (weight t) (1/2) := by
    unfold weight
    fun_prop (disch := norm_num)
  have he : weight t (1/2) ≤ 2*variation (1/2) t := by
    refine le_of_tendsto_of_tendsto hw.continuousWithinAt
      (hasDerivAt_iff_tendsto_slope_left_right.mp h).1 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with a ha ha'
    have h₀ : 0 < a := ha'
    have h₁ : a < 1/2 := ha
    rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr h₁)]
    unfold f
    rw [show (1:ℝ)-1/2=1/2 by norm_num, sub_self, sub_zero]
    have heq : weight t a * (a-1/2) =
        -(lead a * exp (-a*t) * (1-(1+t)*exp (-t))) := by
      unfold weight lead
      ring
    rw [heq]
    linarith only [complementary_sharp h₀ h₁ ht]
  unfold weight at he
  linarith only [he]

/-- Equation (5), quantitative first variation with c₀ = 1/40. -/
theorem midpoint {t : ℝ} (ht : 0 ≤ t) :
    1/40 * min (t^2) 1 * exp (-(1/2)*t) ≤ variation (1/2) t := by
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (shape_lower ht)
    (show 0 ≤ 1/8 * exp (-(1/2)*t) by positivity)).trans (midpoint_sharp ht))
  ring

#print axioms hurst_deriv
#print axioms midpoint_sharp
#print axioms midpoint
end
end KiwiLean.P4b
