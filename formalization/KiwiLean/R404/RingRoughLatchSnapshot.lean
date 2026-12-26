import KiwiLean.R404.RingRoughLatchPrice

/-! The entire angular input is reduced to finite joint scalar
prices of increasing path bits in literal Cartesian boxes. No
cornered or multiply connected geometry is needed in this input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

open Banks

theorem sharp_of_box_prices (charts : DomainCharts) (read : BoxPrices) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c :=
  sharp_of_room_prices charts (read.rooms charts)

theorem snapshot_of_box_prices (charts : DomainCharts) (read : BoxPrices)
    {Z : Set ℝ} (ct : Z.Countable)
    (paths : ∃ᶠ e in 𝓝[>] (0:ℝ), RectanglePricesAt (cleanRaster Z ct) e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) :=
  snapshot_of_room_prices charts (read.rooms charts) ct paths

#print axioms sharp_of_box_prices
#print axioms snapshot_of_box_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
