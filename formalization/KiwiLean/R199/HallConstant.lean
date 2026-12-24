import KiwiLean.R199.RealSigns
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

/-!
# R199 §4: elementary numerical separation of the real spectrum endpoint

Use t+1 ≥ 2√t in the integral defining d. For the logarithm it is
enough to use exp(0.027) ≥ 1.027 and the certified bounds for e.
All decimal literals in this proof are exact rationals.
-/

namespace KiwiLean.R199

open Real MeasureTheory

private theorem sqrt_exp_lower : 1.648656 < √(exp 1) :=
  (lt_sqrt (by norm_num)).mpr (by linarith [exp_one_gt_d9])

private theorem log_lower : 0.973 < log (1 + √(exp 1)) := by
  apply (lt_log_iff_exp_lt (by positivity)).mpr
  apply lt_of_mul_lt_mul_right _ (exp_pos (0.027 : ℝ)).le
  rw [← exp_add,show (0.973 : ℝ) + 0.027 = 1 by norm_num]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (0.027 : ℝ))
    (show (0:ℝ) ≤ 1 + √(exp 1) by positivity)
  linarith [exp_one_lt_d9,sqrt_exp_lower]

private theorem integral_upper :
    (∫ t : ℝ in (1:ℝ)..√(exp 1), log t / (t+1)) ≤ 2 - 3/2 * √(√(exp 1)) := by
  have he : 1 ≤ √(exp 1) := by linarith [sqrt_exp_lower]
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc (1:ℝ) (√(exp 1))) : 0 < t := by
    rw [Set.uIcc_of_le he] at ht
    exact lt_of_lt_of_le zero_lt_one ht.1
  have hlog : ContinuousOn log (Set.uIcc (1:ℝ) (√(exp 1))) :=
    continuousOn_id.log fun t ht => (hpos t ht).ne'
  have hf : IntervalIntegrable (fun t => log t / (t+1)) volume 1 (√(exp 1)) :=
    (hlog.div (continuous_id.add continuous_const).continuousOn
      fun t ht => (add_pos (hpos t ht) zero_lt_one).ne').intervalIntegrable
  have hg : IntervalIntegrable (fun t => log t / (2*√t)) volume 1 (√(exp 1)) :=
    (hlog.div (continuous_const.mul continuous_sqrt).continuousOn
      fun t ht => (mul_pos (by norm_num) (sqrt_pos.mpr (hpos t ht))).ne').intervalIntegrable
  apply (intervalIntegral.integral_mono_on he hf hg ?_).trans
  · have hd (t : ℝ) (ht : t ∈ Set.uIcc (1:ℝ) (√(exp 1))) :
        HasDerivAt (fun x : ℝ => √x * (log x - 2)) (log t / (2*√t)) t := by
      have hp := hpos t ht
      have hs := sqrt_pos.mpr hp
      convert (hasDerivAt_sqrt hp.ne').mul ((hasDerivAt_log hp.ne').sub_const 2) using 1
      field_simp
      nlinarith [sq_sqrt hp.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg,log_sqrt (exp_pos _).le,log_exp,
      sqrt_one,log_one]
    exact le_of_eq (by ring)
  · intro t ht
    have hp : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    exact div_le_div_of_nonneg_left (log_nonneg ht.1) (by positivity)
      (by nlinarith [sq_nonneg (√t - 1),sq_sqrt hp.le])

theorem hallD_gt : (13:ℝ)/20 < hallD := by
  have hr : 1.284 < √(√(exp 1)) :=
    (lt_sqrt (by norm_num)).mpr (by linarith [sqrt_exp_lower])
  unfold hallD
  linarith [log_lower,integral_upper]

theorem alpha_gt : (33:ℝ)/40 < alpha := by
  unfold alpha
  linarith [hallD_gt]

end KiwiLean.R199
