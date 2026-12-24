import KiwiLean.R404.Dec23RawAreaAtoms
import KiwiLean.R404.Dec23CamiaAxialChart
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Exact Dirac counting measure on the actual finite Bernoulli cluster,
transported to axial coordinates. A soft ensemble test is therefore the
literal lattice spatial average, with the same radius and area normalization. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology Classical BigOperators

/-- Equality pathwise, not an expectation asymptotic. The joint support-area
observable in the ordinary continuum topology uses exactly the lattice Dirac
weights, at the same aperture, origin, and total cluster mass. -/
theorem area_soft_occupation_lattice (R:ℝ) (a:ℝ≥0) (C:Finset Site) (hc:C.Nonempty)
    (φ:(ℝ×ℝ)→ᵇℝ≥0) (ψ:ℝ→ᵇℝ≥0) (θ:ℝ≥0→ℝ≥0):
    UnmarkedArea.softOccupation φ ψ θ (areaFiniteSupport R C hc,areaClusterMeasure R a C)=
    θ (a*(C.card:ℝ≥0))*(a*∑v∈C,φ (areaPoint R v)*ψ (UnmarkedArea.viewRadius (areaFiniteSupport R C hc) (areaPoint R v))):=by
  rw [UnmarkedArea.softOccupation,areaClusterMeasure_mass,areaClusterMeasure_eval]
  rfl

#print axioms areaClusterMeasure_eval
#print axioms areaClusterMeasure_mass
#print axioms area_soft_occupation_lattice
end KiwiLean.R404.Triangular.RecordCross
end
