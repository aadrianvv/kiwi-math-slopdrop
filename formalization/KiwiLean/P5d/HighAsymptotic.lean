import KiwiLean.P5d.HighSqueeze
import KiwiLean.P5d.HighLower
import KiwiLean.P5d.HighUpper

/-! The identity-covariance exponent has reciprocal dimension as
its leading term, with an explicit one-sided block error. -/
namespace KiwiLean.P5d.High
open Filter Real
open scoped Topology
noncomputable section

theorem identity_error :
    ∀ᶠ d : ℕ in atTop,
      |(d:ℝ)*exponent (identityMatrix d) - 1| ≤ 660 * √(logb 2 d / d) := by
  filter_upwards [scale_eventual,eventually_ge_atTop 2] with d hs hd
  refine price_squeeze hd hs ?_ ?_
  · simpa using identity_lower hd
  · intro A B L D p a β h
    exact identity_upper h.dim h.moment h.base h.factor h.room h.length h.nonneg h.beta
      h.bad h.small h.good

theorem identity_limit :
    Tendsto (fun d : ℕ ↦ (d:ℝ)*exponent (identityMatrix d)) atTop (𝓝 1) := by
  have ht : Tendsto (fun d : ℕ ↦ 660 * √(logb 2 d / d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using root_ratio_zero.const_mul (660:ℝ)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [identity_error,ht.eventually_lt_const hε] with d hd he
  rw [Real.dist_eq]
  exact hd.trans_lt he

/-- In particular one may take a vanishing upper-exponent sequence. -/
theorem identity_vanish :
    Tendsto (fun d : ℕ ↦ exponent (identityMatrix d)) atTop (𝓝 0) := by
  have ht : Tendsto (fun d : ℕ ↦ (d:ℝ)*exponent (identityMatrix d) / d)
      atTop (𝓝 0) := identity_limit.div_atTop tendsto_natCast_atTop_atTop
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact mul_div_cancel_left₀ _ (by positivity : (d:ℝ) ≠ 0)

#print axioms identity_error
#print axioms identity_limit
#print axioms identity_vanish
end
end KiwiLean.P5d.High
