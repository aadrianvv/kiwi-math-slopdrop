import KiwiLean.R404.ReservoirRecords

/-! Actual conditional marginals without importing the final profile. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace KiwiLean.R404
namespace ReservoirPartition

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Set Ω} {V : Ω → ℕ∞} (R : ReservoirPartition μ S V ι)

def marginal (i : ι) (k : Fin (R.count i)) : Measure ℕ :=
  (μ[|R.record i]).map (R.hiddenMass i k)

theorem isProbabilityMeasure_marginal (i : ι) (hi : μ (R.record i) ≠ 0) (k : Fin (R.count i)) :
    IsProbabilityMeasure (R.marginal i k) := by
  let : IsProbabilityMeasure (μ[|R.record i]) := cond_isProbabilityMeasure hi
  exact (Measure.isProbabilityMeasure_map_iff (R.measurable_hidden i k).aemeasurable).mpr inferInstance


end ReservoirPartition
end KiwiLean.R404
end
