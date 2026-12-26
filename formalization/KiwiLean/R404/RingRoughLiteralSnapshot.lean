import KiwiLean.R404.RingRoughLiteralRead

/-! Disk amplitude from joint prices in literal rectangular domains
with pairs of long separated terminals inside. Only original
unpainted increasing events enter the hypothesis. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

open Banks

def LiteralPrices := PositivePrices {D | Literal D}

theorem LiteralPrices.boxes (read : LiteralPrices) : BoxPrices := by
  apply transfer read
  rintro E ⟨R,t,pat,rfl⟩
  exact R.literal_adjoin pat

theorem sharp_of_literal_prices (charts : DomainCharts) (read : LiteralPrices) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c :=
  sharp_of_box_prices charts read.boxes

theorem snapshot_of_literal_prices (charts : DomainCharts) (read : LiteralPrices)
    {Z : Set ℝ} (ct : Z.Countable)
    (paths : ∃ᶠ e in 𝓝[>] (0:ℝ), RectanglePricesAt (cleanRaster Z ct) e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) :=
  snapshot_of_box_prices charts read.boxes ct paths

#print axioms sharp_of_literal_prices
#print axioms snapshot_of_literal_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
