import KiwiLean.R033.LogTruncation
import Mathlib.Probability.HasLaw

/-! Reflection around a fixed value preserves the log-weighted second
moment. In particular centering and orienting the law for a positive
mean requires no extra moment hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem reflected_moment_load {γ : ℝ} (hg : 0 ≤ γ) (m x : ℝ) :
    momentLoad (fun y : ℝ => m-y) γ x ≤
      (1+2*|m|)^2 * log (3+2*|m|)^γ + (4*2^γ)*momentLoad (fun y : ℝ => y) γ x := by
  have l (y : ℝ) : 0 ≤ log (2+|y|) := Real.log_nonneg (by linarith [abs_nonneg y])
  have u := l x
  have v := l (m-x)
  unfold momentLoad
  rcases le_total |x| (1+|m|) with h|h
  · have b : |m-x| ≤ 1+2*|m| := (abs_sub _ _).trans (by linarith)
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply mul_le_mul _ (rpow_le_rpow v (log_le_log (by positivity) (by linarith)) hg)
      (by positivity) (by positivity)
    rw [←sq_abs (m-x)]
    exact pow_le_pow_left₀ (abs_nonneg _) b _
  have b : |m-x| ≤ 2*|x| := (abs_sub _ _).trans (by linarith)
  have lh : log (2+|m-x|) ≤ 2*log (2+|x|) := by
    have e : 2+|m-x| ≤ (2+|x|)^2 := by nlinarith [abs_nonneg x]
    simpa only [Real.log_pow,Nat.cast_ofNat] using log_le_log (by positivity) e
  apply le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _)
    (rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg m])) _))
  have sh : (m-x)^2 ≤ (2*|x|)^2 := by
    rw [←sq_abs (m-x)]
    exact pow_le_pow_left₀ (abs_nonneg _) b _
  apply (mul_le_mul sh (rpow_le_rpow v lh hg) (by positivity) (sq_nonneg _)).trans_eq
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) u,mul_pow, sq_abs]
  ring

theorem reflected_shift_moment (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {γ : ℝ} (hg : 0 ≤ γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν)
    (m : ℝ) :
    Integrable (momentLoad (fun x : ℝ => x) γ) (ν.map (fun x => m-x)) := by
  have mm : Measurable (momentLoad (fun x : ℝ => x) γ) := by unfold momentLoad; fun_prop
  rw [integrable_map_measure mm.aestronglyMeasurable (by fun_prop)]
  refine ((integrable_const ((1+2*|m|)^2 * log (3+2*|m|)^γ)).add
    (mom.const_mul (4*2^γ))).mono_nonneg ?_ ?_ ?_
  · exact (mm.comp (show Measurable (fun x : ℝ => m-x) by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    exact mul_nonneg (sq_nonneg _) (rpow_nonneg (Real.log_nonneg
      (by linarith [abs_nonneg (m-x)] : 1 ≤ 2+|m-x|)) _)
  exact Eventually.of_forall (reflected_moment_load hg m)

theorem translated_unit_law (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (unit : Var[id;ν] = 1) {γ : ℝ} (hg : 0 ≤ γ)
    (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν) :
    let m := ∫ x, x ∂ν
    let ρ := ν.map (fun x => m-x)
    (∫ x, x ∂ρ) = 0 ∧ (∫ x, x^2 ∂ρ) = 1 ∧ Integrable (momentLoad (fun x : ℝ => x) γ) ρ := by
  intro m ρ
  have lp : MemLp id 2 ν := memLp_two_of_variance_ne_zero aestronglyMeasurable_id
    (unit.trans_ne one_ne_zero)
  have I : Integrable (fun x : ℝ => x) ν := lp.integrable (by norm_num)
  have neg : Measurable (fun x : ℝ => m-x) := by fun_prop
  refine ⟨?_,?_,reflected_shift_moment ν hg mom m⟩
  · unfold ρ
    rw [integral_map neg.aemeasurable (by fun_prop),integral_sub (integrable_const _) I]
    simp [m]
  unfold ρ
  rw [integral_map neg.aemeasurable (by fun_prop)]
  rw [variance_eq_integral aemeasurable_id] at unit
  simp_rw [sub_sq_comm m]
  exact unit

#print axioms translated_unit_law
end KiwiLean.R033
