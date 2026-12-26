import KiwiLean.R404.RingRoughFreeAll

/-! The only averaged tests needed have interior terminals
with distinct levels and no contacts with any wall. Conversely those
tests follow from the ordinary critical segment criterion. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

namespace Query

theorem GenericAverages.prices (pay : GenericAverages) : SegmentPrices := by
  intro F sub
  choose T h using fun i : F => resolve (sub _ i.property)
  have eq : common F = panel T := by
    ext ω
    simp only [common,panel,Set.mem_ofPred_eq,h]
    exact ⟨fun m i => m _ i.property, fun m i hi => m ⟨i,hi⟩⟩
  rw [eq]
  exact pay.all T

theorem generic_iff : GenericAverages ↔ AveragePrices := by
  refine ⟨fun h => average_iff_segment.mpr h.prices,?_⟩
  intro pay ι _ F _
  let S := Finset.univ.image fun i => (F i).vote
  have sub (E) (h : E ∈ S) : E ∈ segments := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (F i).member
  have eq : common S = panel F := by
    ext
    simp [S,common,panel]
  obtain ⟨p,h⟩ := pay S sub
  rw [eq] at h
  exact ⟨p,h⟩

#print axioms generic_iff
end Query

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
