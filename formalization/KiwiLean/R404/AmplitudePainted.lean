import KiwiLean.R404.AmplitudeSquare

/-! # Reduction to diagonal critical comparisons on painted crossings

The first comparison is a one-sided transfer of lower bounds on
marked domains. The second concerns simultaneous padded crossings.
Both use only events with fixed positive inner radii before the mesh
limit. Neither requires a microscopic arm prefactor as input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set Filter PivotalAngle.Amplitude KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem snapshot_of_square_tests (charts : DomainCharts) {ρ : ℝ} (pos : 0 < ρ)
    (small : ρ ≤ 1/10000) (angular : Stable (experiment switched ρ))
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), PaintedTests e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  obtain ⟨c,cp,sharp⟩ := square_rep.sharp charts pos small angular
  exact snapshot_of_painted cp sharp charts input

#print axioms snapshot_of_square_tests
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
