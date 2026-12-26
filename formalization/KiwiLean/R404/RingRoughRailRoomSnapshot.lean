import KiwiLean.R404.RingRoughRailRoomPrice

/-! Disk amplitude, with the angular input restricted to joint
increasing path prices in rectangular and three-quarter rooms.
No critical four-arm, painted-field or corner-arm input is required. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

open Banks

theorem sharp_of_room_prices (charts : DomainCharts) (read : RoomPrices) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c :=
  sharp_of_leaf_prices charts read.leaves

theorem snapshot_of_room_prices (charts : DomainCharts) (read : RoomPrices)
    {Z : Set ℝ} (ct : Z.Countable)
    (paths : ∃ᶠ e in 𝓝[>] (0:ℝ), RectanglePricesAt (cleanRaster Z ct) e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) :=
  snapshot_of_leaf_prices charts read.leaves ct paths

#print axioms sharp_of_room_prices
#print axioms snapshot_of_room_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
