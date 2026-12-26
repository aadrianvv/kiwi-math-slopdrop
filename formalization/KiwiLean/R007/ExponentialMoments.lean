import KiwiLean.R007.ExponentialRounding
import Mathlib.Probability.Moments.Variance
/-! Raw moments and the exact variance of the actual exponential
reference law. This supplies tail control for the infinite left
endpoint, not a surrogate distribution. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

theorem unitExp_pow_moment (k:ℕ) : (∫x:ℝ,x^k ∂unitExp) = (k.factorial:ℝ) := by
  change (∫x:ℝ,x^k ∂volume.withDensity (gammaPDF 1 1))=_
  rw [integral_withDensity_eq_integral_toReal_smul (f:=gammaPDF 1 1) (measurable_gammaPDFReal 1 1).ennreal_ofReal
    (Eventually.of_forall fun x=>ENNReal.ofReal_lt_top) (fun x:ℝ=>x^k)]
  have E : (fun x:ℝ=>(gammaPDF 1 1 x).toReal • x^k) =
      (Ici (0:ℝ)).indicator (fun x:ℝ=>x^k*Real.exp (-x)) := by
    funext x;by_cases hx:0≤x
    · rw [indicator_of_mem (show x∈Ici (0:ℝ) from hx), gammaPDF_of_nonneg hx]
      simp [mul_comm, (Real.exp_pos _).le]
    · rw [indicator_of_notMem (show x∉Ici (0:ℝ) from hx), gammaPDF_of_neg (lt_of_not_ge hx)]
      simp
  rw [E, integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi]
  have F := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(k:ℝ)+1) (r:=1) (by positivity) (by norm_num)
  simpa only [add_sub_cancel_right,Real.rpow_natCast,one_mul,div_one,Real.one_rpow,Real.Gamma_nat_eq_factorial] using F

theorem unitExp_L2 : MemLp (fun x:ℝ=>x) 2 unitExp := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  exact Integrable.of_integral_ne_zero (by rw [unitExp_pow_moment];norm_num)

theorem unitExp_variance : variance (fun x:ℝ=>x) unitExp=1 := by
  rw [variance_eq_sub unitExp_L2]
  have K := unitExp_pow_moment 1
  simp at K
  rw [K]
  change (∫x:ℝ,x^2 ∂unitExp)-1^2=1
  rw [unitExp_pow_moment];norm_num

#print axioms unitExp_pow_moment
#print axioms unitExp_variance
end KiwiLean.R007.BlockFourier
