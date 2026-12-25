import KiwiLean.R404.RingRoundTileChart
import KiwiLean.R398.PeelMarks
/-! # The intrinsic punctured-disk switch never paints a true exterior bank -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Metric KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary

theorem roundTiles_off_exposed {V : Set Site} (D : DiskMap V) {s : ℝ} (small : 10*s < 1)
    (room : 10*s + tileConstant*(radius V)^(-holder) < 1) {x y : Site} (e : Exposed V x y) :
    x ∉ roundTiles D s := by
  intro hx
  let z := middle x y
  have within : z ∈ unionTiles (roundTiles D s) :=
    mem_union.mpr ⟨x,hx,middle_tile e.adj⟩
  have smallProj := mem_closedBall_zero_iff.mp ((roundTiles_chart D small).2 ⟨z,within,rfl⟩)
  have bd : z ∈ frontier (tileRegion V) := e.mem
  have inside := D.inside (frontier_subset_closure bd) (smallProj.trans_lt room)
  rw [(show IsOpen (tileRegion V) from isOpen_interior).frontier_eq] at bd
  exact bd.2 inside

theorem roundTiles_off_banks {V : Set Site} (D : DiskMap V) (P : Pointed V) (d : Domain V)
    (a : Triple) {s : ℝ} (small : 10*s < 1)
    (room : 10*s + tileConstant*(radius V)^(-holder) < 1) :
    Disjoint (roundTiles D s) ((P.quad d a).source ∪ (P.quad d a).target) := by
  apply disjoint_left.mpr
  intro x hx bank
  rcases bank with ⟨y,e,_⟩ | ⟨y,e,_⟩ <;> exact roundTiles_off_exposed D small room e hx

#print axioms roundTiles_off_exposed
#print axioms roundTiles_off_banks
end KiwiLean.R404.Triangular.PivotalAngle
