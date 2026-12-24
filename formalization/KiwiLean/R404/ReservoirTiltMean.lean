import KiwiLean.R404.ReservoirChangeOfLaw
import KiwiLean.R404.ReservoirMeanTilt
import KiwiLean.R404.ReservoirLocalLimit

/-! The affine mean adjustment is realized by literal conditional reservoir
laws on integer counts; the anchor is unchanged. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404

theorem integrable_reservoir_cond {f : ℕ → ℝ} {μ : Measure ℕ}
    (hf : Integrable f μ) (A : Set ℕ) (hA : μ A ≠ 0) :
    Integrable f (ProbabilityTheory.cond μ A) :=
  (hf.mono_measure Measure.restrict_le_self).smul_measure (ENNReal.inv_ne_top.mpr hA)

theorem tiltedReservoir_integral (μ : Measure ℕ) (f : ℕ → ℝ) (A : Set ℕ)
    (hf : Integrable f μ) (hA : μ A ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (∫ j, f j ∂tiltedReservoir μ A (ENNReal.ofReal t)) =
      (1-t)*(∫ j, f j ∂μ) + t*(∫ j, f j ∂ProbabilityTheory.cond μ A) := by
  have H := integrable_reservoir_cond hf A hA
  have htTop : ENNReal.ofReal t ≠ ∞ := ENNReal.ofReal_ne_top
  unfold tiltedReservoir
  rw [integral_add_measure (hf.smul_measure (by finiteness)) (H.smul_measure htTop),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_sub_of_le,ENNReal.toReal_one,
    ENNReal.toReal_ofReal ht,smul_eq_mul,smul_eq_mul]
  · simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ht1
  · exact ENNReal.one_ne_top

def reservoirChoice {ι : Type*} [DecidableEq ι] (P : ι → Measure ℕ) (anchor : ι)
    (tail : ι → Set ℕ) (t : ℝ) (i : ι) : Measure ℕ :=
  if i = anchor then P i else tiltedReservoir (P i) (tail i) (ENNReal.ofReal t)

theorem exists_actual_reservoir_mean_tilt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Measure ℕ) [∀ i, IsProbabilityMeasure (P i)]
    (a : ι) (tail : ι → Set ℕ) (f : ℕ → ℝ) {W target : ℝ}
    (hf : ∀ i, Integrable f (P i)) (hp : ∀ i, i ≠ a → P i (tail i) ≠ 0)
    (hstart : W + (∑ i, ∫ j, f j ∂P i) ≤ target)
    (hend : target ≤ W + (∑ i, keptReservoirMean a (fun i => ∫ j, f j ∂P i)
      (fun i => ∫ j, f j ∂ProbabilityTheory.cond (P i) (tail i)) (1/2) i)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/2 ∧
      (∀ i, IsProbabilityMeasure (reservoirChoice P a tail t i)) ∧
      W + (∑ i, ∫ j, f j ∂reservoirChoice P a tail t i) = target ∧
      reservoirChoice P a tail t a = P a := by
  obtain ⟨t,h0,h1,he,_⟩ := exists_reservoir_mean_tilt _ _ _ hstart hend
  have ht1 : t ≤ 1 := h1.trans (by norm_num)
  refine ⟨t,h0,h1,?_,?_,by simp [reservoirChoice]⟩
  · intro i
    by_cases hi : i=a
    · simpa only [reservoirChoice,ite_eq_left hi] using (inferInstance : IsProbabilityMeasure (P i))
    · rw [reservoirChoice,ite_eq_right hi]
      exact tiltedReservoir_isProbability _ _ (hp i hi) _
        (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ht1)
  · rw [← he]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i=a
    · simp [reservoirChoice,keptReservoirMean,hi]
    · rw [reservoirChoice,ite_eq_right hi,tiltedReservoir_integral _ _ _ (hf i) (hp i hi) h0 ht1,
        keptReservoirMean,ite_eq_right hi]

#print axioms tiltedReservoir_integral
#print axioms exists_actual_reservoir_mean_tilt

end KiwiLean.R404
