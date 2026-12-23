import KiwiLean.S0012.PopulationLimit
import KiwiLean.S0012.GenerationMean

/-! True first moments of the normalized generation sizes, and their
centered increments, directly from the iid tree measure. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν] {m : ℝ} (hm : 0<m) (hν : offspringMean ν=ENNReal.ofReal m)

include hm in
theorem population_nn (n : ℕ) (T : Tree) : 0≤population m n T :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg hm.le _)

include hm hν

theorem population_lintegral (n : ℕ) : ∫⁻ T, ENNReal.ofReal (population m n T) ∂gw ν=1 := by
  have he (T : Tree) : ENNReal.ofReal (population m n T)=(generation T n:ℝ≥0∞)*(ENNReal.ofReal m ^ n)⁻¹ := by
    rw [population,ENNReal.ofReal_div_of_pos (pow_pos hm _),ENNReal.ofReal_natCast,ENNReal.ofReal_pow hm.le,div_eq_mul_inv]
  simp_rw [he]
  have hg : Measurable (fun T : Tree=>(generation T n:ℝ≥0∞)) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp (measurable_generation n)
  rw [lintegral_mul_const _ hg,generation_expected,hν]
  exact ENNReal.mul_inv_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hm).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

theorem population_integrable (n : ℕ) : Integrable (population m n) (gw ν) :=
  ⟨(measurable_population _ _).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ (population_nn hm n))).mpr
    ((population_lintegral ν hm hν n) ▸ (by norm_num))⟩

theorem population_mean_one (n : ℕ) : ∫ T,population m n T ∂gw ν=1 := by
  have h := (ofReal_integral_eq_lintegral_ofReal (population_integrable ν hm hν n) (ae_of_all _ (population_nn hm n))).trans
    (population_lintegral ν hm hν n)
  have he := congrArg ENNReal.toReal h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (population_nn hm n)),ENNReal.toReal_one] using he

theorem increment_integrable (n : ℕ) : Integrable (increment m n) (gw ν) :=
  (population_integrable ν hm hν (n+1)).sub (population_integrable ν hm hν n)

theorem increment_mean_zero (n : ℕ) : ∫ T,increment m n T ∂gw ν=0 := by
  unfold increment
  rw [integral_sub (population_integrable ν hm hν (n+1)) (population_integrable ν hm hν n),population_mean_one ν hm hν,
    population_mean_one ν hm hν,sub_self]

#print axioms population_mean_one
#print axioms increment_mean_zero
end
end KiwiLean.S0012
