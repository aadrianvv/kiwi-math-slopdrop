import KiwiLean.R404.RingRoughBarAdjust

/-! The price hypothesis can be confined to connected
families of common-length vertical probes, with distinct walls,
distinct supporting lines, and any prescribed fixed clearance. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

open Query
variable {R : ℕ}

theorem LinkedAverages.vertical (pay : LinkedAverages R) : VerticalAverages (3*(R+1)) := by
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with m mp F sub
  choose T a eq using fun E : F => from_suite mp (sub E E.property)
  have st := steady T (fun f _ => pay.approx (F:=T ∘ f) (fun u => a (f u)))
  obtain ⟨v,t⟩ := (panel_steady T st).slow.sparse (pay.approx a)
  have e : panel T = common F := by
    ext
    simp only [panel,common,Set.mem_ofPred_eq,eq,Subtype.forall]
  rw [e] at t
  exact ⟨v,t.cesaro.congr fun n => by rw [div_eq_inv_mul,total]⟩

theorem linked_iff (R : ℕ) : LinkedAverages R ↔ AveragePrices :=
  ⟨fun h => (vertical_iff _).mp h.vertical,
    fun h _ _ F _ _ d lk => connected_iff.mpr h F d lk⟩

#print axioms linked_iff

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
