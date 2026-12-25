import KiwiLean.R404.RingRoughCapConnector
import KiwiLean.R404.RingRoughSiteGauge
import KiwiLean.R404.RingSpanningGeometry
/-! # A source component that docks every near arm at an actual rough-wall site -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Complex Metric Real Cardy Boundary KiwiLean.R404.Triangular
def nearDock {V:Set Site} (D:Pointed V) (t h ε:ℝ) (s:Site):Set Site:=
  rimPiece {v|v∈V ∧ D.tipDist t v≤h+ε} s
theorem true_tile_at_angle {V:Set Site} (D:Pointed V) (t:ℝ):∃s∈V,D.edge t∈tile s:=by
  have inside:=D.toDiskMap.map_closure (D.closed t)
  rw [closure_tiles] at inside
  exact mem_union.mp inside
theorem nearDock_contains {V:Set Site} (D:Pointed V) {t h ε:ℝ} (pos:0≤h)
    (tiny:tileConstant*(radius V)^(-holder)≤ε) {s:Site} (vs:s∈V) (mark:D.edge t∈tile s)
    {x:Site} (vx:x∈V) (near:D.tipDist t x≤h):x∈D.nearDock t h ε s:=by
  let f:=fun z:ℂ=>dist z (D.d*direction t)
  have lips:∀u v,f u-f v≤dist u v:=fun u v=>sub_le_iff_le_add.mpr (dist_triangle u v _)
  have conv (c:ℝ):Convex ℝ {z|f z≤c}:=convex_closedBall _ _
  have orig:f (D.d*direction t)≤h:=(dist_self _).le.trans pos
  rw [D.tipDist_project] at near
  have p:=chart_sublevel_to_bank D.toDiskMap f lips conv vx vs (D.closed t) mark orig near
  apply p.symm.mono
  intro v m
  exact ⟨m.1,(D.tipDist_project t v).symm ▸ (m.2.trans (add_le_add_right tiny h))⟩
theorem nearDock_to_mark {V:Set Site} (D:Pointed V) {t h ε:ℝ} {s x:Site}
    (mem:x∈D.nearDock t h ε s):Walk (D.nearDock t h ε s) s x:=by
  have root:s∈D.nearDock t h ε s:=Walk.refl mem.1
  exact rimPiece_connected _ s s root x mem
#print axioms true_tile_at_angle
#print axioms nearDock_contains
#print axioms nearDock_to_mark
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
