import KiwiLean.R404.ReservoirTiltMean
import KiwiLean.R404.ReservoirVarianceGap

/-! A tilt at most one half preserves at least half the characteristic gap.
This lemma controls the literal conditional-law mixture, including its
frequency-dependent centering. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal BigOperators

namespace KiwiLean.R404

theorem centeredPhase_integrable (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (θ c : ℝ) :
    Integrable (fun j : ℕ => Complex.exp ((θ:ℂ)*(((j:ℂ)-(c:ℂ))*I))) μ :=
  (integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun _ => by simp [Complex.norm_exp,Complex.mul_re,Complex.sub_im])

theorem norm_centeredPhaseMean_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (θ c : ℝ) : ‖centeredPhaseMean μ θ c‖ ≤ 1 := by
  unfold centeredPhaseMean
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [Complex.norm_exp,Complex.mul_re,Complex.sub_im,probReal_univ]

theorem norm_tilted_centeredPhase_le_of_gap (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set ℕ) (hA : μ A ≠ 0) {t θ c γ : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1/2) (hγ : 0 ≤ γ)
    (hGap : ‖centeredPhaseMean μ θ c‖ ≤ 1-γ) :
    ‖centeredPhaseMean (tiltedReservoir μ A (ENNReal.ofReal t)) θ c‖ ≤ 1-γ/2 := by
  let f (j : ℕ) := Complex.exp ((θ:ℂ)*(((j:ℂ)-(c:ℂ))*I))
  have hP : IsProbabilityMeasure (ProbabilityTheory.cond μ A) := by
    constructor
    rw [cond_apply' MeasurableSet.univ μ,inter_univ, ENNReal.inv_mul_cancel hA (by finiteness)]
  have hp := centeredPhase_integrable μ θ c
  have hc := centeredPhase_integrable (ProbabilityTheory.cond μ A) θ c
  have hWeight : ENNReal.ofReal t ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ht1.trans (by norm_num))
  have hMix :
      centeredPhaseMean (tiltedReservoir μ A (ENNReal.ofReal t)) θ c =
        (1-t) • centeredPhaseMean μ θ c + t • centeredPhaseMean (ProbabilityTheory.cond μ A) θ c := by
    change (∫ j, f j ∂tiltedReservoir μ A (ENNReal.ofReal t)) =
      (1-t) • (∫ j, f j ∂μ) + t • (∫ j, f j ∂ProbabilityTheory.cond μ A)
    unfold tiltedReservoir
    rw [integral_add_measure (hp.smul_measure (by finiteness))
      (hc.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_sub_of_le hWeight ENNReal.one_ne_top,ENNReal.toReal_one,ENNReal.toReal_ofReal ht]
  rw [hMix]
  exact norm_mixture_le_of_gap ht ht1 hγ hGap (norm_centeredPhaseMean_le_one _ _ _)

#print axioms norm_tilted_centeredPhase_le_of_gap
end KiwiLean.R404
