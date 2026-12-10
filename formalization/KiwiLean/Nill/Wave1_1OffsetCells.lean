import KiwiLean.Nill.Wave1_1NearestCells

open Set MeasureTheory
open scoped Pointwise ENNReal
namespace KiwiLean.Wave1_1

/-- Nearest-cell counting with a lattice translated by an arbitrary offset.
The translated cells have the same measure and cover, and keep the same displacement. -/
theorem nearestCell_count_sandwich_offset
    {E L : Type*} [NormedAddCommGroup E] [LinearOrder L] [AddCommGroup L]
    [Countable L] [MeasurableSpace E] [BorelSpace E] [Module ℝ E]
    [AddAction L E] [MeasurableConstVAdd L E]
    (μ : Measure E) [VAddInvariantMeasure L E μ] (c : L →+ E)
    (p : E) (hshift : MeasurePreserving (fun x : E => x + p) μ μ)
    (haction : ∀ (g : L) (x : E), g +ᵥ x = x + c g)
    (hpres : ∀ g : L, MeasurePreserving (fun x : E => g +ᵥ x) μ μ)
    (horder : ∀ a b t : L, a + t < b + t ↔ a < b)
    (hfinite : ∀ (x : E) (R : ℝ), {i | dist x (c i) ≤ R}.Finite)
    (tile : Set E) (htile : IsAddFundamentalDomain L tile μ) (hunit : μ tile = 1)
    (K : Set E) (counted : Finset L) (R δ : ℝ)
    (hK : Convex ℝ K) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hcounted : ∀ i, i ∈ counted ↔ c i - p ∈ K)
    (hcover : ∀ x, ∃ i, dist x (c i) ≤ R)
    (hball : ∀ v : E, ‖v‖ ≤ R → v ∈ δ • K) :
    μ ((1 - δ) • K) ≤ (counted.card : ℝ≥0∞) ∧
      (counted.card : ℝ≥0∞) ≤ μ ((1 + δ) • K) := by
  let cells (i : L) := (fun x => x + p) ⁻¹' nearestCell c i
  have hu := nearestCell_fundamental μ c haction horder hfinite
  have hzero := (hu.measure_eq htile).trans hunit
  refine lattice_cell_sandwich (fun i => c i - p) cells μ K counted δ hK hδ hδ₁
    hcounted ?_ ?_ ?_ ?_ ?_
  · intro x
    exact nearestCell_cover c hfinite (x+p)
  · intro i x hi
    have H := nearestCell_radius c R hcover (show x+p ∈ nearestCell c i from hi)
    rw [dist_eq_norm] at H
    have h₁ : x - (c i - p) = x+p-c i := by abel
    have h₂ : c i - p - x = -(x+p-c i) := by abel
    exact ⟨hball _ (by rwa [h₁]), hball _ (by rwa [h₂, norm_neg])⟩
  · intro i
    exact (nearestCell_measurable c i).preimage hshift.measurable
  · intro i hi j hj hij
    exact Disjoint.preimage _ (nearestCell_disjoint c hij)
  · intro i
    have hpre : (fun x : E => i +ᵥ x) ⁻¹' nearestCell c i = nearestCell c 0 := by
      ext x
      simpa only [mem_preimage, zero_add, haction] using nearestCell_add_iff c horder 0 i x
    have heq := (hpres i).measure_preimage (nearestCell_measurable c i).nullMeasurableSet
    rw [hpre, hzero] at heq
    exact (hshift.measure_preimage (nearestCell_measurable c i).nullMeasurableSet).trans heq.symm

#print axioms nearestCell_count_sandwich_offset
end KiwiLean.Wave1_1

