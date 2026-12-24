import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Equisquare-integrability in norm implies uniform integrability at one.
The point is that the bound is independent of the projection. -/
namespace KiwiLean.P4a
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {f : ℕ → Ω → ℝ} {C : ℝ} {R : ℝ≥0}

theorem square_eLp_bound (hm : ∀ i, Measurable (f i)) (hp : ∀ i x, 0 ≤ f i x)
    (hb : ∀ i, (∫⁻ x, (ENNReal.ofReal (f i x))^2 ∂μ) ≤ ENNReal.ofReal C) :
    ∃ B : ℝ≥0, ∀ i, eLpNorm (f i) 2 μ ≤ B := by
  let r := (ENNReal.ofReal C) ^ (1 / (2:ℝ))
  have hr : r ≠ ∞ := by unfold r; finiteness
  refine ⟨r.toNNReal,fun i ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hr,eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num) (by norm_num) (hm i).aestronglyMeasurable,ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  have he (x : Ω) : ‖f i x‖ₑ ^ (2:ℝ) = (ENNReal.ofReal (f i x))^2 := by
    rw [Real.enorm_eq_ofReal (hp i x)]
    norm_cast
  simp_rw [he]
  exact hb i

theorem square_uniform [IsProbabilityMeasure μ]
    (hb : ∀ i, eLpNorm (f i) 2 μ ≤ R) : UniformIntegrable f 1 μ := by
  refine ⟨?_,R,fun i ↦ (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    (hb i)⟩
  have hc : Continuous (fun ε : ℝ≥0∞ ↦ (R:ℝ≥0∞) * ε ^ (1/(2:ℝ))) :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp ENNReal.continuous_rpow_const
  have ht : Tendsto (fun ε : ℝ≥0∞ ↦ (R:ℝ≥0∞) * ε ^ (1/(2:ℝ))) (𝓝 0) (𝓝 0) := by
    simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] using hc.tendsto 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
    fun ε ↦ ?_
  refine iSup_le fun i ↦ iSup_le fun s ↦ iSup_le fun hs ↦ ?_
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (by norm_num : (1:ℝ≥0∞) ≤ 2) zero_lt_one).trans ?_
  rw [Measure.restrict_apply_univ,ENNReal.toReal_one,ENNReal.toReal_ofNat,
    show (1:ℝ)/1 - 1/2 = 1/2 by norm_num]
  exact mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb i))
    (ENNReal.rpow_le_rpow hs (by norm_num))

#print axioms square_eLp_bound
#print axioms square_uniform
end
end KiwiLean.P4a
