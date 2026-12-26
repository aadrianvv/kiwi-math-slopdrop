import KiwiLean.R033.StationaryClock

/-! A limit for the doubling ratio upgrades a logarithmic persistence rate to an asymptotic equivalent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff



theorem sublinear_doubling {f : ℝ → ℝ}
    (small : Tendsto (fun t => f t / t) atTop (𝓝 0))
    (diff : Tendsto (fun t => f (2*t) - 2*f t) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp diff (ε/2) (half_pos ep))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with t nt tp
  have pos (k : ℕ) : t ≤ 2^k*t := le_mul_of_one_le_left tp.le (one_le_pow₀ (by norm_num))
  have step (k : ℕ) : 2^k * (|f t| - ε/2) ≤ |f (2^k*t)| - ε/2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have d := hN _ (nt.trans (pos k))
      rw [Real.dist_eq,sub_zero] at d
      have b := abs_sub_abs_le_abs_sub (2*f (2^k*t)) (f (2*(2^k*t)))
      rw [abs_sub_comm (2*f _),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
      rw [pow_succ',mul_assoc,mul_assoc 2 _ t]
      linarith only [ih,d,b]
  have grow : Tendsto (fun k : ℕ => 2^k*t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const tp
  have lim := (small.comp grow).abs
  rw [abs_zero] at lim
  have b : (|f t| - ε/2)/t ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds lim (Eventually.of_forall fun k => ?_)
    change _ ≤ |f (2^k*t) / (2^k*t)|
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^k*t)]
    have hk := (step k).trans (sub_le_self _ (half_pos ep).le)
    exact (div_le_div_iff₀ tp (by positivity)).mpr (by
      linarith only [mul_le_mul_of_nonneg_right hk tp.le])
  rw [Real.dist_eq,sub_zero]
  linarith only [ep,(div_le_iff₀ tp).mp b]

#print axioms sublinear_doubling
end KiwiLean.R033
