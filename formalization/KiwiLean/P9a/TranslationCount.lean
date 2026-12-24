import Mathlib.MeasureTheory.Measure.Real
import KiwiLean.P9a.FiniteIncidence

/-! A finite swap of incidences for two measurable bodies. -/
namespace KiwiLean.P9a.Geometry
open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

variable {E : Type} [MeasurableSpace E]

theorem real_incidence_bound {I : Type} {s : Finset I} {F : I → Set E}
    {μ : Measure E} {A : Set E} {m : ℝ} (hm : 0 ≤ m) (hA : MeasurableSet A)
    (hF : ∀ i ∈ s, MeasurableSet (F i)) (hsub : ∀ i ∈ s, F i ⊆ A) (hfin : μ A ≠ ⊤)
    (h : ∀ x ∈ A, ((s.filter fun i ↦ x ∈ F i).card : ℝ) ≤ m) :
    ∑ i ∈ s, μ.real (F i) ≤ m * μ.real A := by
  refine (real_incidence_upper hA hF hsub hfin (m := ⌊m⌋₊)
    (fun x hx ↦ Nat.le_floor (h x hx))).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.floor_le hm) measureReal_nonneg

variable [NormedAddCommGroup E] [BorelSpace E]
  (μ : Measure E) [μ.IsNegInvariant] [μ.IsAddLeftInvariant]

private def cut (A B : Set E) (z : E) : Set E := A ∩ ((fun x ↦ z - x) ⁻¹' B)

private theorem measurable_cut {A B : Set E} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (z : E) : MeasurableSet (cut A B z) :=
  hA.inter (hB.preimage (continuous_const.sub continuous_id).measurable)

theorem translation_count {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfin : μ B ≠ ⊤) (s : Finset E) {m n : ℕ}
    (h : ∀ x ∈ A, m ≤ (s.filter fun z ↦ z-x ∈ B).card)
    (k : ∀ y ∈ B, (s.filter fun z ↦ z-y ∈ A).card ≤ n) :
    (m : ℝ) * μ.real A ≤ (n : ℝ) * μ.real B := by
  have swap (z : E) : μ (cut A B z) = μ (cut B A z) := by
    have e : cut B A z = (fun x ↦ z - x) ⁻¹' (cut A B z) := by
      ext x
      simp [cut, and_comm]
    rw [e, (μ.measurePreserving_sub_left z).measure_preimage
      (measurable_cut hA hB z).nullMeasurableSet]
  have h₁ : (m : ℝ≥0∞) * μ A ≤ ∑ z ∈ s, μ (cut A B z) := by
    refine incidence_lower hA (fun z _ ↦ measurable_cut hA hB z) ?_
    intro x hx
    simpa only [cut, mem_inter_iff, mem_preimage, hx, true_and] using h x hx
  have h₂ : ∑ z ∈ s, μ (cut B A z) ≤ (n : ℝ≥0∞) * μ B := by
    refine incidence_upper hB (fun z _ ↦ measurable_cut hB hA z)
      (fun z _ ↦ inter_subset_left) ?_
    intro y hy
    simpa only [cut, mem_inter_iff, mem_preimage, hy, true_and] using k y hy
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)
    ((h₁.trans_eq (Finset.sum_congr rfl fun z _ ↦ swap z)).trans h₂)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hh
  exact hh

#print axioms translation_count
end
end KiwiLean.P9a.Geometry
