import KiwiLean.R404.RingCanonicalDiskMarks
import KiwiLean.R404.PivotalPhysical

/-! # Lattice round replicas of individual marked quadrilaterals

At every sufficiently fine *real* mesh a fresh round lattice domain
realizes the requested relative conformal radius and the actual
boundary offsets of the source quad, simultaneously. This is a geometric
construction; it does not assert equality of any crossing probability. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem rounded_replica (charts : DomainCharts) {Q : Quad} (marked : MarkedQuad Q)
    {α : ℝ} (one : 1 ≤ α) (two : α < 2) :
    ∀ᶠ M : ℝ in atTop, ∃ E : Quad, MarkedQuad E ∧ E.sites = disk (α*M+2) ∧
      M ≤ radius E.sites ∧ radius E.sites < 2*M ∧
      α*M+1 ≤ radius E.sites ∧ radius E.sites ≤ α*M+3 ∧
      ‖E.offsets-Q.offsets‖ ≤ 2*(tileConstant*(radius E.sites)^(-holder)) := by
  obtain ⟨U,d,D,b,_,tag,rfl⟩ := marked
  let g := min (min (b 0) (b 1-b 0)) (min (b 2-b 1) (2*π-b 2))
  have gp : 0 < g := lt_min (lt_min (tag.range 0).1 (sub_pos.mpr tag.first))
    (lt_min (sub_pos.mpr tag.next) (sub_pos.mpr (tag.range 2).2))
  have ok := canonical_disk_marks charts b gp
    ((min_le_left ..).trans (min_le_left ..)) ((min_le_left ..).trans (min_le_right ..))
    ((min_le_right ..).trans (min_le_left ..)) ((min_le_right ..).trans (min_le_right ..)) one two
  filter_upwards [ok] with M h
  obtain ⟨lo,hi,ml,mh,dom,P,a,tip,reg,_,small⟩ := h
  exact ⟨P.quad dom a,⟨_,dom,P,a,tip,reg,rfl⟩,rfl,lo,hi,ml,mh,small⟩

#print axioms rounded_replica
end KiwiLean.R404.Triangular.PivotalAngle
