import KiwiLean.R404.RingRoughSupportCoord
import KiwiLean.R404.RingBankEndpointTrim
/-! # The genuine affine guard on each original lattice tile
Keeping the negative-tip small chord ball on one side and an affine disk
halfspace on the other prevents a shortcut through a fjord on either port. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Complex Metric Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer
def guardLevel {V:Set Site} (D:Pointed V) (x:Site):ℝ:=faceLevel D.d⁻¹ (D.project (center x))
theorem guardLevel_eq {V:Set Site} (D:Pointed V) (x:Site):D.guardLevel x=1+(D.relative (center x)).re:=rfl
theorem pi_direction : direction π = -1 := Boundary.formula _ |>.trans Complex.exp_pi_mul_I
theorem tipDist_project {V:Set Site} (D:Pointed V) (t:ℝ) (x:Site):
    D.tipDist t x=dist (D.project (center x)) (D.d*direction t):=by
  change dist (D.relative (center x)) (direction t)=_
  calc
    _ = dist (D.relative (center x)) (D.relative (D.edge t)) := congrArg (dist _) (D.relative_edge t).symm
    _ = dist (D.project (center x)) (D.project (D.edge t)) := D.relative_dist _ _
    _ = _ := congrArg (dist _) (D.edge_project t)
theorem guardLevel_le_tip {V:Set Site} (D:Pointed V) (x:Site):D.guardLevel x≤D.tipDist π x:=by
  rw [guardLevel_eq,tipDist,pi_direction]
  exact support_le_negOne_chord _
theorem chord_sq_le_guardLevel {V:Set Site} (D:Pointed V) {x:Site} (vx:x∈V):
    (D.tipDist π x)^2≤2*D.guardLevel x:=by
  have inside:=D.project_closure (tile_subset_closure vx (center_tile x))
  rw [mem_closedBall,dist_zero_right] at inside
  have bound:‖D.relative (center x)‖≤1:=by rw [relative,norm_mul,norm_inv,D.unit,inv_one,one_mul];exact inside
  rw [guardLevel_eq,tipDist,pi_direction]
  exact negOne_chord_sq bound
theorem guard_value_at_remote {V:Set Site} (D:Pointed V) {t:ℝ} (close:|t-2*π|≤1/2):
    (3/2:ℝ)≤faceLevel D.d⁻¹ (D.d*direction t):=by
  have eq:direction (2*π)=1:=by simpa only [zero_add,at_zero] using (periodic 0)
  have near:dist (direction t) 1≤1/2:=eq ▸ ((Boundary.upper t (2*π)).trans close)
  have pay:=faceLevel_lip (u:=(1:ℂ)) (by simp) (1:ℂ) (direction t)
  rw [dist_comm] at pay
  simp only [faceLevel,one_mul,one_re] at pay ⊢
  rw [inv_mul_cancel_left₀ D.nz]
  linarith only [pay,near]
theorem guardLevel_touch {V:Set Site} (D:Pointed V) {e:ℝ} (mesh:D.Mesh e)
    {x:Site} (vx:x∈V) {t:ℝ} (hit:D.edge t∈tile x):
    faceLevel D.d⁻¹ (D.d*direction t)-D.guardLevel x≤e:=by
  have pay:=faceLevel_lip (u:=D.d⁻¹) (by rw [norm_inv,D.unit,inv_one])
    (D.project (D.edge t)) (D.project (center x))
  have hh:=pay.trans (mesh x vx _ hit _ (center_tile _))
  rwa [D.edge_project] at hh
#print axioms chord_sq_le_guardLevel
#print axioms guard_value_at_remote
#print axioms guardLevel_touch
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
