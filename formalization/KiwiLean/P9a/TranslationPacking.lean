import KiwiLean.P9a.TranslationCount

/-! A finite packing argument using only the covering property of a
discrete subgroup. No measurable choice of a fundamental domain is needed. -/
namespace KiwiLean.P9a.Geometry
open Set MeasureTheory
open scoped Pointwise Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsNegInvariant] [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]

/-- Points in an enlarged local body are counted against those in an enlarged
global body. The covering set C itself need not be measurable. -/
theorem translation_packing (L : Submodule ℤ E) [DiscreteTopology L] {A B C : Set E}
    (hA : IsCompact A) (hB : IsCompact B) (hC : ∀ x : E, ∃ l ∈ L, x - l ∈ C)
    (V W : Finset E) (hV : ∀ v ∈ V, v ∈ L) (h₁ : ∀ v ∈ V, ∀ c ∈ C, v - c ∈ B)
    (h₂ : ∀ a ∈ A, ∀ c ∈ C, a + c ∈ L → a + c ∈ W) :
    (V.card : ℝ) * μ.real A ≤ (W.card : ℝ) * μ.real B := by
  have hZ : Set.Finite ((A+B) ∩ (L : Set E)) := by
    refine Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      (hA.add hB).isBounded ?_
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    rw [← Submodule.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discreteTopology
  refine translation_count μ hA.measurableSet hB.measurableSet hB.measure_ne_top hZ.toFinset ?_ ?_
  · intro x hx
    obtain ⟨l, hl, hxl⟩ := hC x
    refine Finset.card_le_card_of_injOn (fun v ↦ v+l) ?_
      (fun _ _ _ _ he ↦ add_right_cancel he)
    intro v hv
    have hh : v+l-x ∈ B := by
      rw [show v+l-x = v-(x-l) by abel]
      exact h₁ v hv _ hxl
    refine Finset.mem_filter.mpr ⟨hZ.mem_toFinset.mpr ⟨?_, L.add_mem (hV v hv) hl⟩, hh⟩
    exact Set.mem_add.mpr ⟨x, hx, v+l-x, hh, by abel⟩
  intro y hy
  obtain ⟨l, hl, hyl⟩ := hC y
  refine Finset.card_le_card_of_injOn (fun z ↦ z-l) ?_
    (fun _ _ _ _ he ↦ by simpa only [sub_add_cancel] using congrArg (· + l) he)
  intro z hz
  obtain ⟨hz', hzy⟩ := Finset.mem_filter.mp hz
  have hzL := (hZ.mem_toFinset.mp hz').2
  have he : z-y+(y-l) = z-l := by abel
  have hh := h₂ (z-y) hzy (y-l) hyl (he.symm ▸ L.sub_mem hzL hl)
  rwa [he] at hh

#print axioms translation_packing
end
end KiwiLean.P9a.Geometry
