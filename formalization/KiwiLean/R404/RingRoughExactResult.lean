import KiwiLean.R404.RingRoughExactFaces

/-! The disk prefactor and the negative snapshot now use the same
critical input. Each query is an ordinary path test between two
nondegenerate disjoint horizontal or vertical segments inside a
rectangle, under exact integer dilation of all coordinates. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

open Banks

def SegmentPrices : Prop := PositivePrices Exact.segments

theorem segment_countable : Exact.segments.Countable := by
  let f := fun D : Rect => (D.xlo,D.xhi,D.ylo,D.yhi)
  have : Countable Rect := Function.Injective.countable (f:=f) (by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h
    simp only [f,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    rfl)
  let g := fun t : Rect × Rect × Rect × Bool => Exact.event t.1 t.2.1 t.2.2.1 t.2.2.2
  apply (countable_range g).mono
  rintro E ⟨D,P,Q,b,_,_,_,_,_,_,rfl⟩
  exact ⟨(D,P,Q,b),rfl⟩

theorem segment_increasing {E : Signal} (mem : E ∈ Exact.segments) (n : ℕ) :
    Monotone (fun u => u ∈ E n) := by
  obtain ⟨D,P,Q,b,_,_,_,_,_,_,rfl⟩ := mem
  rw [Exact.event,← path_vote]
  exact Probe.increasing ..

theorem SegmentPrices.complete (pay : SegmentPrices) : ∃ G, Complete G :=
  Exact.complete (Exact.prices (Exact.patterns_of_segments pay))

theorem sharp_of_segment_prices (charts : DomainCharts) (read : SegmentPrices) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c := by
  obtain ⟨_,law⟩ := read.complete
  exact sharp_of_literal_prices charts law.prices

theorem snapshot_of_segment_prices (charts : DomainCharts) (read : SegmentPrices) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  obtain ⟨_,law⟩ := read.complete
  exact snapshot_of_complete charts law

#print axioms segment_countable
#print axioms sharp_of_segment_prices
#print axioms snapshot_of_segment_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
