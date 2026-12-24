import KiwiLean.R404.Dec24SpatialEq6Core

/-! Exact good spatial cutoff specification, independent of the vague limit. -/

noncomputable section
open Set Filter MeasureTheory Function
open scoped ENNReal NNReal Classical Real BigOperators Topology
namespace KiwiLean.R404.Triangular
def GoodSpatialCutoff {σ : Type*} {lam : ℝ} (P : σ → NearCriticalSpatialPath lam) (K : ℝ) : Prop :=
  ∃ A ≥ 0,
    (∀ j, ∀ᶠ R : ℝ in atTop,
      ∀ L : ℕ, 0 < L → (L:ℝ) ≤ (euclideanCutoffBoxScale K*R)/2 →
        (siteLaw ((P j).p R)).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ A*(L:ℝ)^(-armExponent)) ∧
    (∀ (m : ℕ), 0 < m → ∀ y : Fin m → ℝ×ℝ,
      spatialInterior K y → SpatialEq6Inputs P K y)


end KiwiLean.R404.Triangular
end
