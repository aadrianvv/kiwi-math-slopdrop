import KiwiLean.R404.RingRoundContinuum
import KiwiLean.R398.PeelTileHolder

/-! # The conformal support of the wired hexagonal disk has only mesh error

The lower inclusion is exact. On the outside the sole error is one
normalized tile diameter, uniformly over even very rough marked boards.
No local quadratic distortion or tangent-square convention enters. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Metric KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel

theorem roundTiles_chart {V : Set Site} (D : DiskMap V) {s : ℝ} (small : 10*s < 1) :
    closedBall 0 (10*s) ⊆ D.project '' (unionTiles (roundTiles D s)) ∧
    D.project '' (unionTiles (roundTiles D s)) ⊆
      closedBall 0 (10*s + tileConstant*(radius V)^(-holder)) := by
  constructor
  · intro w hw
    have cl := closedBall_subset_closedBall small.le hw
    have h : D.map w ∈ roundRegion D s := by rw [roundRegion_eq_map D small.le]; exact ⟨w,hw,rfl⟩
    obtain ⟨x,xt⟩ := tile_near (D.map w)
    exact ⟨D.map w,mem_union.mpr ⟨x,⟨D.map w,h,xt⟩,xt⟩,D.left cl⟩
  rintro z ⟨y,inc,rfl⟩
  obtain ⟨x,hx,t⟩ := mem_union.mp inc
  obtain ⟨p,hp,u⟩ := hx
  have within : x ∈ V := roundTiles_sub D small ⟨p,hp,u⟩
  have dif := D.power_mesh x within y t p u
  have dis := dist_triangle (D.project y) (D.project p) 0
  rw [dist_zero_right,dist_zero_right] at dis
  exact mem_closedBall_zero_iff.mpr (dis.trans ((add_le_add dif hp.2).trans_eq (add_comm ..)))

#print axioms roundTiles_chart
end KiwiLean.R404.Triangular.PivotalAngle

