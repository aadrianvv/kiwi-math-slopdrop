import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Basic

open Set MeasureTheory
open scoped Pointwise ENNReal

namespace KiwiLean.Wave1_1

/-- A measurable cell partition gives a two-sided lattice point estimate for a
convex set, once the cell displacements in both directions fit in its small
dilate.  The lattice is represented by its inclusion `center`. -/
theorem lattice_cell_sandwich
    {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {L : Type*} (center : L → E) (cell : L → Set E)
    (μ : Measure E) (K : Set E) (counted : Finset L) (δ : ℝ)
    (hK : Convex ℝ K) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hcounted : ∀ i, i ∈ counted ↔ center i ∈ K)
    (hcover : ∀ x, ∃ i, x ∈ cell i)
    (hdelta : ∀ i x, x ∈ cell i →
      x - center i ∈ δ • K ∧ center i - x ∈ δ • K)
    (hmeas : ∀ i, MeasurableSet (cell i))
    (hdisj : (↑counted : Set L).PairwiseDisjoint cell)
    (hunit : ∀ i, μ (cell i) = 1) :
    μ ((1 - δ) • K) ≤ (counted.card : ℝ≥0∞) ∧
      (counted.card : ℝ≥0∞) ≤ μ ((1 + δ) • K) := by
  let U := ⋃ i ∈ counted, cell i
  have hU : μ U = (counted.card : ℝ≥0∞) := by
    dsimp [U]
    rw [measure_biUnion_finset hdisj (fun i _ => hmeas i)]
    simp [hunit]
  have hInside : (1 - δ) • K ⊆ U := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x
    have hsum : x + (center i - x) ∈ ((1 - δ) • K) + δ • K :=
      Set.add_mem_add hx (hdelta i x hi).2
    rw [← hK.add_smul (sub_nonneg.mpr hδ₁) hδ] at hsum
    have hscalar : 1 - δ + δ = 1 := sub_add_cancel 1 δ
    rw [hscalar, one_smul, add_sub_cancel] at hsum
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨(hcounted i).mpr hsum, hi⟩⟩
  have hOutside : U ⊆ (1 + δ) • K := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hic, hix⟩ := Set.mem_iUnion.mp hi
    have hcenter : center i ∈ (1 : ℝ) • K := by
      simpa only [one_smul] using (hcounted i).mp hic
    have hsum : center i + (x - center i) ∈ ((1 : ℝ) • K) + δ • K :=
      Set.add_mem_add hcenter (hdelta i x hix).1
    rw [← hK.add_smul zero_le_one hδ, add_sub_cancel] at hsum
    exact hsum
  exact ⟨hU ▸ measure_mono hInside, hU ▸ measure_mono hOutside⟩

#print axioms lattice_cell_sandwich
end KiwiLean.Wave1_1

