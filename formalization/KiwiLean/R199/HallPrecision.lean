import KiwiLean.R199.HallConstant

/-!
# R199: tighter elementary separation of the Hall constant

The rational tangent inequality 2(t-1) ≤ (1+t) log t costs only a
cubic primitive of the logarithm and gives hallD > 0.655.
-/

namespace KiwiLean.R199

open Real MeasureTheory

private theorem log_tangent {t : ℝ} (ht : 1 ≤ t) :
    2*(t-1) ≤ (1+t) * log t := by
  let f := fun x : ℝ => (1+x)*log x - 2*(x-1)
  have hd (x : ℝ) (hx : x ∈ Set.Ici (1:ℝ)) :
      HasDerivAt f (log x + x⁻¹ - 1) x := by
    have xp := zero_lt_one.trans_le (Set.mem_Ici.mp hx)
    convert (((hasDerivAt_id' x).const_add (1:ℝ)).mul (hasDerivAt_log xp.ne')).sub
      (((hasDerivAt_id' x).sub_const 1).const_mul 2) using 1
    field_simp; ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1:ℝ))
    (f := f) (f' := fun x => log x + x⁻¹ - 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => by
      have xp := zero_lt_one.trans_le (Set.mem_Ici.mp (interior_subset hx))
      linarith [one_sub_inv_le_log_of_pos xp])
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [f,log_one] at h
  linarith

theorem hall_integral_precise :
    (∫ t : ℝ in (1:ℝ)..√(exp 1), log t / (t+1)) ≤ 7/96 := by
  have he : 1 ≤ √(exp 1) := by
    exact (le_sqrt (by norm_num) (exp_pos _).le).mpr (by linarith [exp_one_gt_two])
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc (1:ℝ) (√(exp 1))) : 0 < t := by
    rw [Set.uIcc_of_le he] at ht
    exact zero_lt_one.trans_le ht.1
  have hlog : ContinuousOn log (Set.uIcc (1:ℝ) (√(exp 1))) :=
    continuousOn_id.log fun t ht => (hpos t ht).ne'
  have hf : IntervalIntegrable (fun t => log t / (t+1)) volume 1 (√(exp 1)) :=
    (hlog.div (continuous_id.add continuous_const).continuousOn
      fun t ht => (add_pos (hpos t ht) zero_lt_one).ne').intervalIntegrable
  have hg : IntervalIntegrable (fun t => log t * (2+log t) / (4*t)) volume 1 (√(exp 1)) :=
    ((hlog.mul (continuousOn_const.add hlog)).div (continuous_const.mul continuous_id).continuousOn
      fun t ht => (mul_pos (by norm_num) (hpos t ht)).ne').intervalIntegrable
  apply (intervalIntegral.integral_mono_on he hf hg ?_).trans
  · have hd (t : ℝ) (ht : t ∈ Set.uIcc (1:ℝ) (√(exp 1))) :
        HasDerivAt (fun x : ℝ => (log x)^2/4 + (log x)^3/12)
          (log t * (2+log t)/(4*t)) t := by
      have d := hasDerivAt_log (hpos t ht).ne'
      convert ((d.pow 2).div_const 4).add ((d.pow 3).div_const 12) using 1
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg,log_sqrt (exp_pos _).le,log_exp,log_one]
    norm_num
  · intro t ht
    have hp : 0 < t := zero_lt_one.trans_le ht.1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (log_tangent ht.1) (log_nonneg ht.1)]

theorem hallD_precise : (655:ℝ)/1000 < hallD := by
  have hs : 1.6487 < √(exp 1) := (lt_sqrt (by norm_num)).mpr (by linarith [exp_one_gt_d9])
  have hl : 0.9735 < log (1 + √(exp 1)) := by
    apply (lt_log_iff_exp_lt (by positivity)).mpr
    apply lt_of_mul_lt_mul_right _ (exp_pos (0.0265 : ℝ)).le
    rw [← exp_add,show (0.9735 : ℝ) + 0.0265 = 1 by norm_num]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (0.0265 : ℝ))
      (show (0:ℝ) ≤ 1 + √(exp 1) by positivity)
    linarith [exp_one_lt_d9]
  unfold hallD
  linarith [hall_integral_precise]

end KiwiLean.R199
