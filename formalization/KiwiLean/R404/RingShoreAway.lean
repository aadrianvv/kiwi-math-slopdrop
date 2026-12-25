import KiwiLean.R404.RingRoundTileChart
import KiwiLean.R404.RingBankEndpointTrim
import KiwiLean.R404.RingWiredExterior
/-! # The exposed shoulder of the central wired disk is away from all tips -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.Triangular.PivotalAngle

theorem round_shore_clear {V : Set Site} (D : Pointed V) {s : ℝ} (small : 10*s<1)
    {x : Site} (hx : x∈V) (shore : x∈RimRead.shore (roundTiles D.toDiskMap s)) (t : ℝ) :
    1-(10*s + 2*(tileConstant*(radius V)^(-holder))) ≤ D.tipDist t x := by
  obtain ⟨y,cy,adj⟩ := shore
  let z := middle x y
  have tz : z ∈ tile y := by unfold z; rw [middle_swap]; exact middle_tile (adjacent_symm adj)
  have zMid := mem_closedBall_zero_iff.mp ((roundTiles_chart D.toDiskMap small).2
    ⟨z,mem_union.mpr ⟨y,cy,tz⟩,rfl⟩)
  have dif := D.toDiskMap.power_mesh x hx (center x) (center_tile _) z (middle_tile adj)
  have pc := dist_triangle (D.project (center x)) (D.project z) 0
  rw [dist_zero_right,dist_zero_right] at pc
  have nr : ‖D.relative (center x)‖ = ‖D.project (center x)‖ := by
    rw [relative,norm_mul,norm_inv,D.unit,inv_one,one_mul]
  have cone := dist_triangle (direction t) (D.relative (center x)) 0
  rw [dist_zero_right,Boundary.unit,dist_comm (direction t) _,dist_zero_right,nr] at cone
  change _ ≤ dist (D.relative (center x)) (direction t)
  change ‖D.project z‖≤10*s + tileConstant*(radius V)^(-holder) at zMid
  linarith only [cone,pc,zMid,dif]

#print axioms round_shore_clear
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
