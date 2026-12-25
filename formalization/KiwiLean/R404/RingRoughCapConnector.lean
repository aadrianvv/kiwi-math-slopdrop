import KiwiLean.R404.RingRimRoomShadow
import KiwiLean.R398.PeelTileHolder
import Mathlib.Analysis.Convex.Topology
/-! # Two genuine triangular-lattice connectors for a curved-wall cap
A segment of the *chart*, not an unverified physical inward normal, connects
a nearby site to a true boundary tile. A one-sided price coordinate can be
kept small or kept large all along the route, even in a jagged fjord. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Metric Complex Real KiwiLean.R404.Triangular
theorem convex_chart_connector {V:Set Site} (D:DiskMap V) {E:Set ℂ}
    (conv:Convex ℝ E) (unit:E⊆closedBall (0:ℂ) 1) {s t:ℂ} (se:s∈E) (te:t∈E)
    {x y:Site} (vx:x∈V) (vy:y∈V) (sx:D.map s∈tile x) (ty:D.map t∈tile y):
    Walk {v:Site|v∈V ∧ ∃u∈E,dist (D.project (center v)) u≤tileConstant*(radius V)^(-holder)} x y:=by
  let K:=D.map '' E
  have cov:K⊆unionTiles V:=by
    rintro z ⟨w,uw,rfl⟩
    rw [←closure_tiles];exact D.map_closure (unit uw)
  have cont:=D.regular.2
  rw [closure_ball _ one_ne_zero] at cont
  have run:=room_shadow_walk (V:=V) (K:=K) cov (conv.isPreconnected.image _ (cont.mono unit))
    (p:=x) (q:=y) ⟨vx,_,⟨s,se,rfl⟩,sx⟩ ⟨vy,_,⟨t,te,rfl⟩,ty⟩
  apply run.mono
  rintro v ⟨iv,_,⟨u,eu,rfl⟩,touch⟩
  refine ⟨iv,u,eu,?_⟩
  have pay:=D.power_mesh v iv _ (center_tile v) _ touch
  rwa [D.left (unit eu)] at pay
theorem chart_sublevel_to_bank {V:Set Site} (D:DiskMap V) (f:ℂ→ℝ)
    (lip:∀u v,f u-f v≤dist u v) (cv:∀a:ℝ,Convex ℝ {z|f z≤a})
    {x y:Site} (vx:x∈V) (vy:y∈V) {ξ:ℂ} (unit:ξ∈closedBall (0:ℂ) 1) (endpt:D.map ξ∈tile y)
    {a:ℝ} (f0:f ξ≤a) (low:f (D.project (center x))≤a):
    Walk {v:Site|v∈V ∧ f (D.project (center v))≤a+tileConstant*(radius V)^(-holder)} x y :=by
  have xc:=tile_subset_closure vx (center_tile x)
  let E:=closedBall (0:ℂ) 1∩{z:ℂ|f z≤a}
  have run:=convex_chart_connector D ((convex_closedBall (0:ℂ) 1).inter (cv a)) (show E⊆_ from inter_subset_left)
    (s:=D.project (center x)) (t:=ξ) ⟨D.project_closure xc,low⟩ ⟨unit,f0⟩ vx vy
    (by rw [D.right xc];exact center_tile _) endpt
  apply run.mono
  rintro v ⟨z,u,h,bound⟩
  have hu:f u≤a:=h.2
  exact ⟨z,by linarith only [hu,lip (D.project (center v)) u,bound]⟩
theorem chart_superlevel_to_bank {V:Set Site} (D:DiskMap V) (f:ℂ→ℝ)
    (lip:∀u v,f u-f v≤dist u v) (cv:∀a:ℝ,Convex ℝ {z|a≤f z})
    {x y:Site} (vx:x∈V) (vy:y∈V) {ξ:ℂ} (unit:ξ∈closedBall (0:ℂ) 1) (endpt:D.map ξ∈tile y)
    {a:ℝ} (f0:a≤f ξ) (high:a≤f (D.project (center x))):
    Walk {v:Site|v∈V ∧ a-tileConstant*(radius V)^(-holder)≤f (D.project (center v))} x y :=by
  have xc:=tile_subset_closure vx (center_tile x)
  let E:=closedBall (0:ℂ) 1∩{z:ℂ|a≤f z}
  have run:=convex_chart_connector D ((convex_closedBall (0:ℂ) 1).inter (cv a)) (show E⊆_ from inter_subset_left)
    (s:=D.project (center x)) (t:=ξ) ⟨D.project_closure xc,high⟩ ⟨unit,f0⟩ vx vy
    (by rw [D.right xc];exact center_tile _) endpt
  apply run.mono
  rintro v ⟨z,u,h,bound⟩
  have pay:=lip u (D.project (center v))
  rw [dist_comm] at pay
  have hu:a≤f u:=h.2
  exact ⟨z,by linarith only [hu,pay,bound]⟩
#print axioms chart_sublevel_to_bank
#print axioms chart_superlevel_to_bank
end KiwiLean.R398.Arm.Transform.Stop.Peel
