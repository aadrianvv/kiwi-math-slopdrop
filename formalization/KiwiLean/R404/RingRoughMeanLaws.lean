import KiwiLean.R404.RingRoughMeanInputs

/-! The single negative snapshot is at the true bias of the
integer mesh. Guard stability supplies a self-dual zoom so that the
same criterion covers zero, both signs and all moving tilts. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

open DiskThreshold

theorem anchor_of_snapshot (guard : GuardStability)
    (snap : ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v)) : StaticAnchor := by
  let q := fun n => nearCriticalProbability (-1) (meshRadius n)
  obtain ⟨v,h⟩ := snap
  have base : Tendsto (natBiasLaw q) atTop (𝓝 v) := by
    refine h.congr fun n => ?_
    apply congrArg meshStateLaw
    exact Prod.ext (Subtype.ext (by simp [meshRadius])) rfl
  have raw : Tendsto (fun n : ℕ => ((q n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-1)) := by
    simpa only [q,meshRadius,Nat.cast_add,Nat.cast_one] using fixed_raw (-1) mesh_pos mesh_big
  exact ⟨q,v,1,one_pos,base,raw,guard.zoom one_pos base raw⟩

theorem all_laws_of_snapshot (charts : DomainCharts)
    (snap : ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v)) : SpatialLaws := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,guard⟩ := arm_inputs charts
  exact (anchor_of_snapshot guard snap).spatial

theorem all_laws_of_average_prices (charts : DomainCharts) (read : AveragePrices) :
    SpatialLaws :=
  all_laws_of_snapshot charts (snapshot_of_average_prices charts read)

#print axioms anchor_of_snapshot
#print axioms all_laws_of_average_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
