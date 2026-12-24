import KiwiLean.R404.Dec23BiasMeshProbability

/-! The exact arbitrary real near-critical bias path specification. -/
noncomputable section
open Set Filter
open scoped Topology
namespace KiwiLean.R404.Triangular
structure NearCriticalSpatialPath (lam : ℝ) where
  p : ℝ → Set.Icc (0:ℝ) 1
  parameter : ℝ → ℝ
  parameter_limit : Tendsto parameter atTop (𝓝 lam)
  parameter_eq : ∀ᶠ R in atTop, (p R:ℝ) = 1/2+parameter R*R^(-(3/4:ℝ))


end KiwiLean.R404.Triangular
end
