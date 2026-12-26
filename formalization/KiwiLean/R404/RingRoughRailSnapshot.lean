import KiwiLean.R404.RingRoughRailPrices

/-! Disk amplitude and the ranked near-state limit from increasing
path prices on windows with one cut per axis. The disk statement
has no tuple assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

open Banks

def LeafPrices := PositivePrices {D | Leaf D}

theorem LeafPrices.separated (charts : DomainCharts) (read : LeafPrices) : SeparatedPrices := by
  obtain ⟨_,_,valid,pass⟩ := countable_leaf_prices charts
  apply pass
  intro F sub
  exact read F (fun D h => valid D (sub D h))

theorem sharp_of_leaf_prices (charts : DomainCharts) (read : LeafPrices) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c :=
  sharp_of_separated_prices charts (read.separated charts)

theorem snapshot_of_leaf_prices (charts : DomainCharts) (read : LeafPrices)
    {Z : Set ℝ} (ct : Z.Countable)
    (paths : ∃ᶠ e in 𝓝[>] (0:ℝ), RectanglePricesAt (cleanRaster Z ct) e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) :=
  snapshot_of_separated_prices charts (read.separated charts) ct paths

#print axioms sharp_of_leaf_prices
#print axioms snapshot_of_leaf_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
