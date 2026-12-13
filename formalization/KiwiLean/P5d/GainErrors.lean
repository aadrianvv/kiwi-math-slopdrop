import KiwiLean.P5d.GainParameters

/-! Error budget for the dyadic grid comparison. -/
namespace KiwiLean.P5d.Gain
open Filter Real
open scoped Topology
noncomputable section

private theorem decay : Tendsto (fun k : ℕ ↦
    (2^k:ℝ) * (2^k:ℝ) * exp (-6*k)) atTop (𝓝 0) := by
  have hr : 2*2*exp (-6) < 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp (6:ℝ)]
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr
  refine he.congr' (Eventually.of_forall (fun k ↦ ?_))
  rw [mul_pow,mul_pow,← exp_nat_mul,mul_comm (k:ℝ)]

private theorem cluster_decay : Tendsto (fun k : ℕ ↦
    (2^k:ℝ) * (2^k:ℝ) * (1/2:ℝ)^(4*k)) atTop (𝓝 0) := by
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (2:ℝ)*2*(1/2)^4 < 1)
  exact he.congr' (Eventually.of_forall (fun k ↦ by rw [mul_pow,mul_pow,← pow_mul]))

private theorem subblock_decay : Tendsto (fun k : ℕ ↦
    (2^k:ℝ) * (3/4:ℝ)^(4*k)) atTop (𝓝 0) := by
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (2:ℝ)*(3/4)^4 < 1)
  exact he.congr' (Eventually.of_forall (fun k ↦ by rw [mul_pow,← pow_mul]))

theorem errors (A V : ℝ) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ e f : ℝ, 0 ≤ e →
      e ≤ (2^k:ℝ)*(d*(2*exp (V/2-6*k))) → f ≤ A*exp (-6*k) →
      ((2^k:ℝ)*f + 2*e + (2^k:ℝ)*(1/2:ℝ)^(4*k))*(2^k:ℝ) ≤ 1 ∧
      2*e + (2^k:ℝ)*(3/4:ℝ)^(4*k) < 1/8 := by
  let D := 2*(d:ℝ)*exp (V/2)
  have he : Tendsto (fun k : ℕ ↦ D*((2^k:ℝ)*(2^k:ℝ)*exp (-6*k))) atTop (𝓝 0) := by
    simpa using decay.const_mul D
  have hf : Tendsto (fun k : ℕ ↦ A*((2^k:ℝ)*(2^k:ℝ)*exp (-6*k))) atTop (𝓝 0) := by
    simpa using decay.const_mul A
  filter_upwards [he.eventually_lt_const (by norm_num : (0:ℝ) < 1/64),
    hf.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    cluster_decay.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    subblock_decay.eventually_lt_const (by norm_num : (0:ℝ) < 1/32)] with k h₁ h₂ h₃ h₄
  intro e f hen he' hf'
  have hu : e * (2^k:ℝ) < 1/64 := by
    rw [sub_eq_add_neg,show -(6*(k:ℝ)) = -6*k by ring,exp_add] at he'
    unfold D at h₁
    linarith only [h₁,mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ (2^k:ℝ))]
  have hv : (2^k:ℝ)*f*(2^k:ℝ) < 1/4 := by
    linarith only [h₂,mul_le_mul_of_nonneg_right hf' (by positivity : 0 ≤ (2^k:ℝ)*(2^k:ℝ))]
  constructor
  · linarith only [hu,hv,h₃]
  · have hh : e ≤ e*(2^k:ℝ) := le_mul_of_one_le_right hen (one_le_pow₀ (by norm_num))
    linarith only [hh,hu,h₄]

#print axioms errors
end
end KiwiLean.P5d.Gain
