import KiwiLean.S0003.GroundFlow

/-! A one-unit smoothing estimate suffices to pass from form
dissipation to a pointwise survival law. The coefficient is
identified and compared to one uniformly in the initial point
up to a one-unit hitting probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Rayleigh

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Q : Form F} {K : Submodule ℝ F} {h : Ground Q K} {A : Flow h}

structure Observation (A : Flow h) (P : ℝ → ℝ) (C : ℝ) where
  R : F →L[ℝ] ℝ
  bound : ‖R‖ ≤ C
  smooth : ∀ t, 0 ≤ t → P (t+1) = R (A.u t)
  survival : P 1 = R Q.one
  positive : ∀ t, 0 ≤ t → 0 ≤ P t

namespace Observation

variable {P : ℝ → ℝ} {C : ℝ} (O : Observation A P C)

def amp := exp (bottom Q K) * O.R (Q.mean h.φ • h.φ)

include O in
lemma cn : 0 ≤ C := (norm_nonneg _).trans O.bound

lemma eval_bound (f : F) : |O.R f| ≤ C * ‖f‖ := by
  rw [← Real.norm_eq_abs]
  exact (O.R.le_opNorm _).trans (mul_le_mul_of_nonneg_right O.bound (norm_nonneg _))

lemma proj_bound : |O.R (Q.mean h.φ • h.φ)| ≤ C * √Q.V := by
  apply (O.eval_bound _).trans
  apply mul_le_mul_of_nonneg_left _ O.cn
  rw [le_sqrt (norm_nonneg _) Q.vol.le,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,h.mass,mul_comm]
  exact (Q.lower h.φ).trans h.mass.le

theorem amp_bound : |O.amp| ≤ exp (bottom Q K) * (C * √Q.V) := by
  rw [amp,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left O.proj_bound (exp_pos _).le

theorem amp_error :
    |O.amp - 1| ≤ (exp (bottom Q K)-1)*(C * √Q.V) +
      C * √(Q.V * bottom Q K / Q.g) + |P 1-1| := by
  have B : |O.R (Q.one - Q.mean h.φ • h.φ)| ≤ C * √(Q.V * bottom Q K / Q.g) := by
    refine (O.eval_bound _).trans (mul_le_mul_of_nonneg_left ?_ O.cn)
    exact le_sqrt_of_sq_le h.mean_residual
  have H := sub_nonneg.mpr (one_le_exp h.rate_nn)
  rw [show O.amp - 1 = ((exp (bottom Q K)-1)*O.R (Q.mean h.φ • h.φ)
    + -O.R (Q.one - Q.mean h.φ • h.φ)) + (P 1-1) by rw [amp,O.survival,map_sub]; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg H,abs_neg]
  exact add_le_add (mul_le_mul_of_nonneg_left O.proj_bound H) B

theorem survival_error (small : bottom Q K < Q.g) {t : ℝ} (tp : 1 ≤ t) :
    |P t - exp (-bottom Q K*t) * O.amp| ≤ C * √Q.V * exp (-Q.g*(t-1)) := by
  have I : P t = O.R (A.u (t-1)) := by
    simpa only [sub_add_cancel] using O.smooth _ (sub_nonneg.mpr tp)
  have J : exp (-bottom Q K*t) * O.amp = O.R (h.coef (t-1) • h.φ) := by
    rw [amp,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← exp_add,
      show -bottom Q K*t + bottom Q K = -bottom Q K*(t-1) by ring,Ground.coef,mul_assoc]
  rw [I,J,← map_sub,← Flow.rest,mul_assoc C]
  exact (O.eval_bound _).trans (mul_le_mul_of_nonneg_left
    (A.rest_decay small (sub_nonneg.mpr tp)) O.cn)

theorem amp_nn (small : bottom Q K < Q.g) : 0 ≤ O.amp := by
  have H := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (sub_pos.mpr small))
  have L : Tendsto (fun t : ℝ => C * √Q.V * exp Q.g *
      exp (-((Q.g - bottom Q K)*t))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using H.const_mul (C * √Q.V * exp Q.g)
  suffices -O.amp ≤ 0 by linarith
  apply ge_of_tendsto L
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t tp
  apply le_of_mul_le_mul_left _ (exp_pos (-bottom Q K*t))
  calc
    _ ≤ P t - exp (-bottom Q K*t) * O.amp := by
      rw [mul_neg]
      linarith only [O.positive t (by linarith)]
    _ ≤ _ := le_abs_self _
    _ ≤ C * √Q.V * exp (-Q.g*(t-1)) := O.survival_error small tp
    _ = _ := by
      rw [mul_assoc (C * √Q.V),← exp_add,mul_left_comm,← exp_add]
      congr 2
      ring

end Observation
end Rayleigh
end KiwiLean.S0003
