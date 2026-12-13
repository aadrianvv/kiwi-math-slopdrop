import KiwiLean.P4b.Orthant
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.DenseEmbedding

/-! Continuity from above for persisting below zero. The grids use only
distinct times. No condition on the probability of touching zero is needed. -/
namespace KiwiLean.P4b
open MeasureTheory Filter Set Gauss
open scoped Topology
noncomputable section

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X : Ω → ℝ → ℝ} {Y : Ξ → ℝ → ℝ} {T q u : ℝ}

def survival (X : Ω → ℝ → ℝ) (μ : Measure Ω) (T : ℝ) : ℝ :=
  μ.real {ω | ∀ t ∈ Icc 0 T, X ω t ≤ 0}

def gridProb (X : Ω → ℝ → ℝ) (μ : Measure Ω) (s : Finset ℝ) : ℝ :=
  Orthant (fun ω (t : ↥s) ↦ X ω t) μ 0

omit [IsFiniteMeasure μ] in
private theorem grid_eq (s : Finset ℝ) :
    gridProb X μ s = μ.real {ω | ∀ t ∈ s, X ω t ≤ 0} := by
  unfold gridProb Orthant
  congr 1
  ext ω
  exact ⟨fun h t ht ↦ h ⟨t, ht⟩, fun h t ↦ h t t.property⟩

def prefixes (z : ℕ → ↥(Icc 0 T)) (n : ℕ) : Finset ℝ :=
  (Finset.range n).image (fun j ↦ (z j : ℝ))

theorem grid_tendsto
    (hm : ∀ t, Measurable fun ω ↦ X ω t) (hc : ∀ᵐ ω ∂μ, Continuous (X ω))
    {z : ℕ → ↥(Icc 0 T)} (hz : DenseRange z) :
    Tendsto (fun n ↦ gridProb X μ (prefixes z n)) atTop (𝓝 (survival X μ T)) := by
  let A (n : ℕ) := {ω | ∀ t ∈ prefixes z n, X ω t ≤ 0}
  have ha (n : ℕ) : MeasurableSet (A n) := by
    rw [show A n = ⋂ t ∈ prefixes z n, {ω | X ω t ≤ 0} by ext ω; simp [A]]
    exact MeasurableSet.biInter (prefixes z n).countable_toSet fun t _ ↦
      measurableSet_le (hm t) measurable_const
  have hd : Antitone A := by
    intro i j hij ω hw t ht
    exact hw t ((Finset.image_mono (fun j ↦ (z j : ℝ)) (Finset.range_mono hij)) ht)
  have he : μ (⋂ n, A n) = μ {ω | ∀ t ∈ Icc 0 T, X ω t ≤ 0} := by
    apply measure_congr
    filter_upwards [hc] with ω hw
    rw [Set.mem_iInter, eq_iff_iff]
    constructor
    · intro h t ht
      refine hz.induction_on (p := fun s ↦ X ω s ≤ 0) ⟨t,ht⟩
        (isClosed_le (hw.comp continuous_subtype_val) continuous_const) ?_
      exact fun j ↦ h (j+1) _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self j)))
    intro h n t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact h _ (z i).property
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (ha n).nullMeasurableSet)
    hd ⟨0, measure_ne_top _ _⟩
  rw [he] at h
  simp_rw [grid_eq]
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h

theorem survival_le_of_grid (hT : 0 ≤ T) (hq : 0 ≤ q)
    (hm : ∀ t, Measurable fun ω ↦ X ω t) (hc : ∀ᵐ ω ∂μ, Continuous (X ω))
    (hm' : ∀ t, Measurable fun ω ↦ Y ω t) (hc' : ∀ᵐ ω ∂ν, Continuous (Y ω))
    (h : ∀ s : Finset ℝ, (∀ t ∈ s, t ∈ Icc 0 T) → gridProb X μ s ≤ (gridProb Y ν s)^q) :
    survival X μ T ≤ (survival Y ν T)^q := by
  let : Nonempty (↥(Icc 0 T)) := ⟨⟨0, le_rfl, hT⟩⟩
  obtain ⟨z, hz⟩ := TopologicalSpace.exists_dense_seq (↥(Icc 0 T))
  refine le_of_tendsto_of_tendsto (grid_tendsto hm hc hz)
    ((grid_tendsto hm' hc' hz).rpow_const (.inr hq)) (Eventually.of_forall fun n ↦
      h (prefixes z n) ?_)
  intro t ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  exact (z i).property

#print axioms grid_tendsto
#print axioms survival_le_of_grid
end
end KiwiLean.P4b
