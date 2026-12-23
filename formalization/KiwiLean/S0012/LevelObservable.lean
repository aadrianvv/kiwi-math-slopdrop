import KiwiLean.S0012.GenerationTests
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Mean of a sum of arbitrary integrable nonnegative offspring rewards
over the actual finite generation. This directly controls the high tail
of the population increment. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def levelObs (g : ℕ→ℝ) (n : ℕ) (T : Tree) : ℝ := ∑ v∈level T n, g (T v)

theorem measurable_levelObs (g : ℕ→ℝ) (n : ℕ) : Measurable (levelObs g n) := by
  have h (T : Tree) : levelObs g n T=∑' v : Address,if v∈level T n then g (T v) else 0 := by
    rw [tsum_eq_sum (s:=level T n)]
    · unfold levelObs; exact Finset.sum_congr rfl fun v hv => by simp [hv]
    · intro v hv; simp [hv]
  simp_rw [show levelObs g n = fun T => ∑' v : Address,if v∈level T n then g (T v) else 0 from funext h]
  exact Measurable.tsum fun v => ((measurable_of_countable g).comp (measurable_pi_apply v)).ite (measurableSet_level_mem n v) measurable_const

variable (ν : Measure ℕ) [IsProbabilityMeasure ν] {m : ℝ} (hm : 0≤m) (hν : offspringMean ν=ENNReal.ofReal m)

include hm hν in
theorem levelObs_nn_mean (n : ℕ) {g : ℕ→ℝ} (hg : ∀ k,0≤g k) (hgI : Integrable g ν) :
    Integrable (levelObs g n) (gw ν) ∧ (∫ T, levelObs g n T ∂gw ν)=m^n*∫ k,g k ∂ν := by
  let f := fun T : Tree => ENNReal.ofReal (g (T []))
  have hf : Measurable f := (measurable_of_countable (fun k => ENNReal.ofReal (g k))).comp (measurable_pi_apply [])
  have hL (T : Tree) : ENNReal.ofReal (levelObs g n T) = generationTest T n f := by
    unfold levelObs generationTest f
    rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => hg (T v))]
    simp [below]
  have he : ∫⁻ T, ENNReal.ofReal (levelObs g n T) ∂gw ν=ENNReal.ofReal (m^n * ∫ k, g k ∂ν) := by
    simp_rw [hL]
    rw [generationTest_expected ν n hf,(root_preserving ν).lintegral_comp (measurable_of_countable (fun k=>ENNReal.ofReal (g k))),hν,
      ←ofReal_integral_eq_lintegral_ofReal hgI (ae_of_all _ hg),ENNReal.ofReal_mul (pow_nonneg hm n),ENNReal.ofReal_pow hm]
  have nn (T : Tree) : 0≤levelObs g n T := Finset.sum_nonneg fun v _=> hg _
  have hI : Integrable (levelObs g n) (gw ν) := ⟨(measurable_levelObs _ _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ nn)).mpr (he ▸ ENNReal.ofReal_lt_top)⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ nn)] at he
  exact ⟨hI,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg nn) (mul_nonneg (pow_nonneg hm _) (integral_nonneg hg))).mp he⟩

#print axioms levelObs_nn_mean
end
end KiwiLean.S0012
