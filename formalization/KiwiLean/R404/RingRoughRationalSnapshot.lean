import KiwiLean.R404.RingRoughRationalPrice

/-! The disk prefactor needs only joint scalar prices for a
countable family of fixed, rational, axis-aligned path tests at
integer mesh radii. All events are increasing in the original field. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

open Banks

theorem sharp_of_rational_prices (charts : DomainCharts) (read : RationalPrices) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c :=
  sharp_of_literal_prices charts read.literal

theorem snapshot_of_rational_prices (charts : DomainCharts) (read : RationalPrices)
    {Z : Set ℝ} (ct : Z.Countable)
    (paths : ∃ᶠ e in 𝓝[>] (0:ℝ), RectanglePricesAt (cleanRaster Z ct) e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) :=
  snapshot_of_literal_prices charts read.literal ct paths

#print axioms sharp_of_rational_prices
#print axioms snapshot_of_rational_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
