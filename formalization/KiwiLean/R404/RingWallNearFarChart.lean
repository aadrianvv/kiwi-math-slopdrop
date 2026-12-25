import KiwiLean.R404.RingRoughWallAngles
import KiwiLean.R404.RingRoughOuterDock
import KiwiLean.R404.RingRoughDocking
import KiwiLean.R398.PeelBand
/-! # Two real exposed-site connectors on a charted jagged board
The near connector costs one tile. For the far connector we stop the original
bright path at its *first* macro exit and use a convex chart halfspace outside a
smaller radius; we never connect two arbitrary sites outside a curved ball. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Real Cardy Boundary KiwiLean.R404.Triangular
theorem true_near_wall_connector {V:Set Site} (D:Pointed V) {e h:ℝ} (pos:0≤h)
    (tiny:tileConstant*(radius V)^(-holder)≤e)
    {x:Site} (vx:x∈V) (close:D.tipDist π x≤h):
    ∃p y,Walk {v|v∈V ∧ D.tipDist π v≤h+e} x p ∧ adjacent p y ∧ y∉V:=by
  obtain ⟨p,vp,term⟩:=D.true_tile_at_angle π
  obtain ⟨y,ext,py⟩:=D.exposed_at_angle vp term
  exact ⟨p,y,(D.nearDock_contains pos tiny vp term vx close).symm,py,ext⟩
theorem true_far_wall_connector {V:Set Site} (D:Pointed V) {b r:ℝ} (pos:0≤b)
    (room:b^2/2≤3/2) (small:r≤b^2/2-tileConstant*(radius V)^(-holder))
    {x:Site} (vx:x∈V) (large:b≤D.tipDist π x):
    ∃p y,Walk {v|v∈V ∧ r≤D.tipDist π v} x p ∧ adjacent p y ∧ y∉V:=by
  obtain ⟨p,vp,term⟩:=D.true_tile_at_angle (2*π)
  obtain ⟨y,ext,py⟩:=D.exposed_at_angle vp term
  have far:=D.remoteDock_contains pos room small (show |2*π-2*π|≤1/2 by norm_num) vp term vx large
  refine ⟨p,y,far.symm.mono ?_,py,ext⟩
  intro v hv
  exact ⟨hv.1,(le_of_not_gt hv.2).trans (D.guardLevel_le_tip v)⟩
theorem chart_first_long_exit {V:Set Site} (D:Pointed V) {e b s:ℝ} {ω:Config} {x y:Site}
    (lip:MeshBound V (D.tipDist π) (2*e)) (close:D.tipDist π x≤s) (far:s<D.tipDist π y)
    (slack:b+2*e≤s) (arm:Walk (openSites ω∩V) x y):
    ∃t,Walk ((openSites ω∩V)∩{v|D.tipDist π v≤s}) x t ∧ b≤D.tipDist π t:=by
  rcases arm.stay_or_first_exit (D:={v|D.tipDist π v≤s}) close with stay|⟨t,z,w,edge,zcol,zoff⟩
  · exact (far.not_ge (Walk.target_mem stay).2).elim
  have high:s<D.tipDist π z:=lt_of_not_ge zoff
  have pay: D.tipDist π z - D.tipDist π t ≤ 2*e:=(abs_le.mp (lip t (Walk.target_mem w).1.2 z zcol.2 edge)).2
  exact ⟨t,w,by linarith only [high,pay,slack]⟩
#print axioms true_near_wall_connector
#print axioms true_far_wall_connector
#print axioms chart_first_long_exit
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed

