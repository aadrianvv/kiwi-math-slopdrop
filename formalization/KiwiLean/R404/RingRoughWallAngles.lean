import KiwiLean.R404.RingRoughCapPorts
/-! # A genuine jagged-wall edge in a chart cap lands on the *true* boundary bank
The offset is taken at the actual midpoint of the exposed pair; no angular mesh point
is substituted for a tile. The same marked tile has a genuine neighbor outside the board. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric Real Cardy Boundary KiwiLean.R404.Triangular
theorem exposed_at_angle {V:Set Site} (D:Pointed V) {t:ℝ} {x:Site} (vx:x∈V) (mark:D.edge t∈tile x):
    ∃y∉V,adjacent x y:=by
  have border:=D.edge_mem t
  rw [frontier_tiles] at border
  obtain ⟨y,hy,hit⟩:=mem_union.mp border.2
  exact ⟨y,hy,(touching mark hit).resolve_left (fun eq=>hy (eq ▸ vx))⟩
theorem exposed_tip_in_actual_bank {V:Set Site} (D:Pointed V) {e h H:ℝ} (mesh:D.Mesh e)
    (margin:2*(h+e)<H) {x y:Site} (vx:x∈V) (out:y∉V) (xy:adjacent x y) (near:D.tipDist π x≤h):
    x∈D.openArcBank (π-H) (π+H):=by
  let t:=D.offset (middle x y)
  have ex:Exposed V x y:=⟨vx,out,xy⟩
  have mark:D.edge t∈tile x:=(D.edge_offset ex.mem).symm ▸ middle_tile xy
  have pay:dist (direction t) (D.relative (center x))≤e:=by
    rw [←D.relative_edge t,D.relative_dist];exact mesh x vx _ mark _ (center_tile _)
  have tip:dist (direction t) (direction π)≤e+h:=(dist_triangle _ _ _).trans (add_le_add pay near)
  have absle:|t-π|≤π:=abs_le.mpr ⟨by linarith only [D.offset_pos (middle x y)],by linarith only [D.offset_le (middle x y)]⟩
  have up:=Boundary.lower absle
  have ab:|t-π|<H:=by linarith only [margin,tip,up]
  refine ⟨y,ex,?_,?_⟩
  · linarith only [(abs_lt.mp ab).1]
  linarith only [(abs_lt.mp ab).2]
#print axioms exposed_at_angle
#print axioms exposed_tip_in_actual_bank
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed

