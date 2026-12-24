import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Finite incidence counting by integration. This will also be applied to
the shell of a convex body and the balls belonging to one group of vertices. -/
namespace KiwiLean.P9a.Geometry
open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

variable {E I : Type} [MeasurableSpace E] {μ : Measure E} {s : Finset I}
  {F : I → Set E} {A : Set E} {m : ℕ}

omit [MeasurableSpace E] in
private theorem incidences_eq (F : I → Set E) (s : Finset I) (x : E) :
    (∑ i ∈ s, ((F i).indicator (fun _ : E ↦ (1 : ℝ≥0∞)) x)) =
      ((s.filter fun i ↦ x ∈ F i).card : ℝ≥0∞) := by
  simp only [Set.indicator, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]

private theorem incidence_integral (hF : ∀ i ∈ s, MeasurableSet (F i)) :
    (∫⁻ x, ∑ i ∈ s, (F i).indicator (fun _ : E ↦ (1 : ℝ≥0∞)) x ∂μ) = ∑ i ∈ s, μ (F i) := by
  rw [lintegral_finsetSum s (fun i hi ↦
    (measurable_indicator_const_iff (1 : ℝ≥0∞)).mpr (hF i hi))]
  exact Finset.sum_congr rfl fun i hi ↦ lintegral_indicator_one (hF i hi)

theorem incidence_lower (hA : MeasurableSet A) (hF : ∀ i ∈ s, MeasurableSet (F i))
    (h : ∀ x ∈ A, m ≤ (s.filter fun i ↦ x ∈ F i).card) :
    (m : ℝ≥0∞) * μ A ≤ ∑ i ∈ s, μ (F i) := by
  rw [← lintegral_indicator_const hA, ← incidence_integral hF]
  apply lintegral_mono
  intro x
  simp only [incidences_eq]
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    exact Nat.cast_le.mpr (h x hx)
  rw [indicator_of_notMem hx]
  exact zero_le

theorem incidence_upper (hA : MeasurableSet A) (hF : ∀ i ∈ s, MeasurableSet (F i))
    (hsub : ∀ i ∈ s, F i ⊆ A)
    (h : ∀ x ∈ A, (s.filter fun i ↦ x ∈ F i).card ≤ m) :
    ∑ i ∈ s, μ (F i) ≤ (m : ℝ≥0∞) * μ A := by
  rw [← lintegral_indicator_const hA, ← incidence_integral hF]
  apply lintegral_mono
  intro x
  simp only [incidences_eq]
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    exact Nat.cast_le.mpr (h x hx)
  rw [indicator_of_notMem hx]
  have he : (s.filter fun i ↦ x ∈ F i) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun i hi hxi ↦ hx (hsub i hi hxi))
  simp [he]

theorem real_incidence_upper (hA : MeasurableSet A) (hF : ∀ i ∈ s, MeasurableSet (F i))
    (hsub : ∀ i ∈ s, F i ⊆ A) (hfin : μ A ≠ ⊤)
    (h : ∀ x ∈ A, (s.filter fun i ↦ x ∈ F i).card ≤ m) :
    ∑ i ∈ s, μ.real (F i) ≤ (m : ℝ) * μ.real A := by
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)
    (incidence_upper hA hF hsub h)
  rw [ENNReal.toReal_sum (fun i hi ↦ ne_top_of_le_ne_top hfin (measure_mono (hsub i hi))),
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at hh
  exact hh

#print axioms incidence_lower
#print axioms real_incidence_upper
end
end KiwiLean.P9a.Geometry
