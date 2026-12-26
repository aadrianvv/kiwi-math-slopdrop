import KiwiLean.R404.RingRoughWallSharp
import KiwiLean.R404.RingRoughBankClean

/-! The angular part of the ranked snapshot needs only probes with
macroscopic rectangular terminals separated by a macroscopic gap.
The more general tuple part uses the generic common raster. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

open Banks

theorem SeparatedPrices.of_punched (prices : PositivePrices {E | PunchedSignal E}) :
    SeparatedPrices := by
  refine ⟨fun _ _ _ _ => 1,?_⟩
  intro F sub
  exact prices F (fun E h => required_punched (sub E h))

theorem sharp_of_punched_prices (charts : DomainCharts)
    (prices : PositivePrices {E | PunchedSignal E}) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c :=
  sharp_of_separated_prices charts (.of_punched prices)

theorem snapshot_of_separated_prices (charts : DomainCharts) (read : SeparatedPrices)
    {Z : Set ℝ} (ct : Z.Countable)
    (paths : ∃ᶠ e in 𝓝[>] (0:ℝ), RectanglePricesAt (cleanRaster Z ct) e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  obtain ⟨ρ,rp,rs,stable⟩ := stable_of_integer_paths charts read.paths
  apply snapshot_of_ring_tests charts rp rs stable
  refine (paths.and_eventually self_mem_nhdsWithin).mono ?_
  exact fun _ h => rings_of_tuple_prices (clean_valid Z ct) charts
    (read.paths.prices charts) h.2 h.1.paths

#print axioms sharp_of_punched_prices
#print axioms snapshot_of_separated_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
