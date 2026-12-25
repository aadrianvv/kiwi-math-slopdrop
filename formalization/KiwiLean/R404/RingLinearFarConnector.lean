import KiwiLean.R404.RingAdaptiveFarSupport
import KiwiLean.R404.RingRoughWallAngles
import KiwiLean.R404.RingRoughDocking
/-! A true exposed-site connector staying at linear chart-distance from an
arbitrary prescribed boundary point. The terminal port can depend on the
given site, which is exactly what a deterministic separator needs. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Complex Metric Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer
theorem linear_far_wall_connector {V:Set Site} (D:Pointed V) (t:ℝ) {x:Site} (vx:x∈V):
    ∃p y,Walk {v|v∈V ∧ D.tipDist t x-tileConstant*(radius V)^(-holder)≤D.tipDist t v} x p ∧ adjacent p y ∧ y∉V:=by
 let ξ:=D.d*direction t
 let z:=D.project (center x)
 obtain ⟨u,un,tight⟩:=exact_chord_support z ξ
 have bound:‖z‖≤1:=mem_closedBall_zero_iff.mp (D.project_closure (tile_subset_closure vx (center_tile x)))
 let a:=(D.d⁻¹*u⁻¹).arg
 have unit:‖D.d⁻¹*u⁻¹‖=1:=by rw [norm_mul,norm_inv,norm_inv,D.unit,un,inv_one,one_mul]
 have coord:D.d*direction a=u⁻¹:=by rw [show direction a=D.d⁻¹*u⁻¹ from argument unit,mul_inv_cancel_left₀ D.nz]
 obtain ⟨p,vp,hit⟩:=D.true_tile_at_angle a
 obtain ⟨y,vy,py⟩:=D.exposed_at_angle vp hit
 have start:faceLevel u z≤faceLevel u (D.d*direction a):=coord ▸ current_support_le_unit_tip un bound
 have way:=chart_superlevel_to_bank D.toDiskMap (faceLevel u) (faceLevel_lip un) (faceLevel_convex u) vx vp
   (D.closed a) hit start le_rfl
 refine ⟨p,y,way.mono ?_,py,vy⟩
 rintro v ⟨iv,lo⟩
 refine ⟨iv,?_⟩
 rw [D.tipDist_project t x,D.tipDist_project t v]
 have h:=faceLevel_lip un (D.project (center v)) ξ
 change faceLevel u z-tileConstant*(radius V)^(-holder)≤faceLevel u (D.project (center v)) at lo
 change dist z ξ-_≤dist _ ξ
 linarith only [lo,h,tight]
#print axioms linear_far_wall_connector
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
