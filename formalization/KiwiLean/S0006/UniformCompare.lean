import KiwiLean.S0006.RotationAverage
import Mathlib.MeasureTheory.Measure.WithDensity

namespace KiwiLean.S0006
open scoped ENNReal
open Set MeasureTheory MeasureTheory.Measure Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform-in-volume on any measurable body between the unit and radius-two
balls is dominated by 2^n times the uniform measure on the radius-two ball. -/
theorem uniform_compare_ball {T : Set E} (hT : MeasurableSet T)
    (h₁ : closedBall (0:E) 1 ⊆ T) (h₂ : T ⊆ closedBall (0:E) 2) :
    uniformIn T ≤ (2:ℝ≥0∞)^(Module.finrank ℝ E) • ballUniform 2 E := by
  let k := (2:ℝ≥0∞)^(Module.finrank ℝ E)
  have hk₀ : k ≠ 0 := by simp [k]
  have hkfin : k ≠ ⊤ := by simp [k]
  have hV₁ : (volume : Measure E) (closedBall 0 1) ≠ 0 := (ball_mass_pos (E:=E) 1 zero_lt_one).ne'
  have hV₁fin := ball_mass_finite (E:=E) 1
  have hV₂ : (volume : Measure E) (closedBall 0 2) = k*volume (closedBall (0:E) 1) := by
    rw [addHaar_closedBall' _ _ (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_pow (by norm_num)]
    simp [k]
  have hinv : ((volume : Measure E) (closedBall 0 1))⁻¹ = k*((volume : Measure E) (closedBall 0 2))⁻¹ := by
    rw [hV₂, ENNReal.mul_inv (Or.inl hk₀) (Or.inl hkfin),← mul_assoc,ENNReal.mul_inv_cancel hk₀ hkfin,one_mul]
  intro A
  rw [uniformIn,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' hT,
    ballUniform,uniformIn,Measure.smul_apply,smul_eq_mul,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply' isClosed_closedBall.measurableSet]
  rw [← mul_assoc,← hinv]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr (measure_mono h₁)) (measure_mono (inter_subset_inter_right _ h₂))

/-- Sampling two independent points from such a body retains the near-span
bound with the additional density factor 4^n. -/
theorem uniform_nearPair_compare [Nontrivial E] {T : Set E} (hT : MeasurableSet T)
    (h₁ : closedBall (0:E) 1 ⊆ T) (h₂ : T ⊆ closedBall (0:E) 2)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (e : E) (he : ‖e‖=1) :
    (uniformIn T).prod (uniformIn T) (nearPair δ e) ≤
      ENNReal.ofReal ((2:ℝ)^(3*Module.finrank ℝ E)*δ^(Module.finrank ℝ E-2)) := by
  let k := (2:ℝ≥0∞)^(Module.finrank ℝ E)
  have : IsProbabilityMeasure (ballUniform 2 E) := ballUniform_prob 2 (by norm_num)
  have hc : uniformIn T ≤ k • ballUniform 2 E := uniform_compare_ball hT h₁ h₂
  have hp := Measure.prod_mono hc hc
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul] at hp
  calc
    _ ≤ ((k*k) • ((ballUniform 2 E).prod (ballUniform 2 E))) (nearPair δ e) := hp _
    _ ≤ k*k*ENNReal.ofReal ((2:ℝ)^(Module.finrank ℝ E)*δ^(Module.finrank ℝ E-2)) := by
      rw [Measure.smul_apply,smul_eq_mul]
      gcongr
      exact nearPair_ball_probability 2 δ (by norm_num) hδ hδ' e he
    _ = _ := by
      have hk : k = ENNReal.ofReal ((2:ℝ)^(Module.finrank ℝ E)) := by rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)]; norm_num [k]
      rw [hk,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show 3*Module.finrank ℝ E = Module.finrank ℝ E+Module.finrank ℝ E+Module.finrank ℝ E by omega, pow_add,pow_add]
      ring

end KiwiLean.S0006
