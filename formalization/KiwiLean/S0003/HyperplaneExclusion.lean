import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Order.Lattice

/-! Exact intensity of the planes separating the origin from at least
one of finitely many test points. The direction space can be the unit
sphere with its normalized surface measure; no independence or Poisson
void identity is assumed in this calculation. -/
namespace KiwiLean.S0003
open MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω]

theorem exclusion_intensity (μ : Measure Ω) (S : Finset ι) (hS : S.Nonempty)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ S, Measurable (f i)) :
    μ.prod (volume : Measure ℝ)
      {p | 0 < p.2 ∧ ∃ i ∈ S, p.2 < f i p.1} =
      ∫⁻ θ, ENNReal.ofReal (max 0 (S.sup' hS (fun i => f i θ))) ∂μ := by
  classical
  let a : Ω → ℝ := fun θ => S.sup' hS (fun i => f i θ)
  have ha : Measurable a := by
    change Measurable (fun θ => S.sup' hS (fun i => f i θ))
    convert Finset.measurable_sup' hS hf using 1
    ext θ
    exact (Finset.sup'_apply hS f θ).symm
  have he : {p : Ω × ℝ | 0 < p.2 ∧ ∃ i ∈ S, p.2 < f i p.1} =
      {p : Ω × ℝ | 0 < p.2 ∧ p.2 < a p.1} := by
    ext p
    simp only [mem_ofPred_eq, a]
    rw [Finset.lt_sup'_iff]
  rw [he,Measure.prod_apply]
  · apply lintegral_congr
    intro θ
    have hh : Prod.mk θ ⁻¹' {p : Ω × ℝ | 0 < p.2 ∧ p.2 < a p.1} =
        Ioo 0 (a θ) := rfl
    rw [hh, Real.volume_Ioo, sub_zero]
    change ENNReal.ofReal (a θ) = ENNReal.ofReal (max 0 (a θ))
    by_cases h : 0 ≤ a θ
    · simp [max_eq_right h]
    · have h' : a θ ≤ 0 := le_of_not_ge h
      rw [max_eq_left h', ENNReal.ofReal_eq_zero.mpr h',ENNReal.ofReal_zero]
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (ha.comp measurable_fst))

#print axioms exclusion_intensity
end
end KiwiLean.S0003
