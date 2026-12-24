import KiwiLean.R404.Dec24ShapeMarkedMomentBudget
import KiwiLean.R404.WeightedMomentWeakLimit

noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction Topology

theorem goodCutoff_marked_mass_weak {σ : Type*} [Nonempty σ] {lam K : ℝ}
    (P : σ → NearCriticalSpatialPath lam) (good : GoodSpatialCutoff P K)
    {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0) :
    ∃ C>0, ∃ ν : FiniteMeasure ℝ, FactorialMomentBudget (ν:Measure ℝ) C ∧
      ∀ j, Tendsto (fun R : ℝ => cutoffMarkedFiniteMeasure φ ((P j).p R) R K) atTop (𝓝 ν) := by
  obtain ⟨C,c,hb⟩ := goodCutoff_marked_mass_budget P good φ
  refine ⟨C,c,?_⟩
  apply weak_tendsto_of_common_factorial_moments atTop _ c hb
  intro k
  obtain ⟨a,ma⟩ := goodCutoff_spatial_volume_moments P good φ k
  refine ⟨a,fun j => (ma j).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  exact (integral_cutoffMarkedFinite_pow φ ((P j).p R) rp K k).symm

#print axioms goodCutoff_marked_mass_weak
end KiwiLean.R404.Triangular
end
