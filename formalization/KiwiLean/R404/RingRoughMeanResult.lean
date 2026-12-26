import KiwiLean.R404.RingRoughMeanJoint

/-! The arithmetic mean criterion is equivalent to the full
critical segment criterion, with no error rate requested. In
particular only the averaged prices need to be identified. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

open Banks

def AveragePrices : Prop :=
  ∀ F : Finset Signal, (∀ E ∈ F, E ∈ Exact.segments) →
    ∃ p : ℝ, Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, (siteLaw critical).real (common F k)) / n) atTop (𝓝 p)

theorem average_iff_segment : AveragePrices ↔ SegmentPrices := by
  refine ⟨Exact.Averaged.prices,?_⟩
  intro pay F sub
  obtain ⟨v,h⟩ := pay F sub
  exact ⟨v,h.cesaro.congr fun n => by rw [div_eq_inv_mul]⟩

theorem sharp_of_average_prices (charts : DomainCharts) (read : AveragePrices) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c :=
  sharp_of_segment_prices charts (average_iff_segment.mp read)

theorem snapshot_of_average_prices (charts : DomainCharts) (read : AveragePrices) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) :=
  snapshot_of_segment_prices charts (average_iff_segment.mp read)

#print axioms average_iff_segment
#print axioms sharp_of_average_prices
#print axioms snapshot_of_average_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
