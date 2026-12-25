import KiwiLean.R404.RingPhysicalBlowup
import Mathlib.Topology.MetricSpace.Thickening
/-! # Every compact physical escape corridor survives the remote hexagonal digitization
All constants refer to the original continuum source; only the target mesh changes.
An edge or vertex contact at an escaping point is harmless. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Metric Complex KiwiLean.R404.Triangular
theorem dilate_dist (c:ℝ) (cp:0≤c) (u v:ℂ) :
    dist ((c:ℂ)*u) ((c:ℂ)*v)=c*dist u v :=by
  rw [dist_eq_norm,dist_eq_norm,←mul_sub,dilate_norm c cp]
theorem separated_scaled_shadows {E K:Set ℂ} {e c:ℝ} (cp:0<c)
    (room:2≤c*e) (sep:Disjoint (cthickening e K) E) :
    Disjoint (wholeShadow (dilate c K)) (wholeShadow (dilate c E)) := by
  apply disjoint_left.mpr
  rintro x ⟨_,⟨u,ku,rfl⟩,hu⟩ ⟨_,⟨v,ev,rfl⟩,hv⟩
  have d:=dist_triangle ((c:ℂ)*v) (center x) ((c:ℂ)*u)
  rw [dilate_dist c cp.le,dist_comm (center x)] at d
  have close:dist v u≤e:=by
    apply (le_of_mul_le_mul_left (a:=c) (le_trans _ room) cp)
    linarith only [d,tile_bound hu,tile_bound hv]
  exact disjoint_left.mp sep (mem_cthickening_of_dist_le v u e K ku close) ev
theorem buffered_escape_excludes {V: Set Site} {E K:Set ℂ} {e c B:ℝ} (cp:0<c)
    (room:2≤c*e) (dom:Domain V) (incl:wholeShadow (dilate c E)⊆V)
    (bound:∀j∈V,euclideanRadius j≤B) (conn:IsPreconnected K)
    (sep:Disjoint (cthickening e K) E) {w:ℂ} (kw:w∈K) (far:B+1<c*‖w‖):
    Disjoint (wholeShadow (dilate c K)) (physicalBlowup c E) := by
  have path:IsPreconnected (dilate c K):=conn.image _ (continuous_const.mul continuous_id).continuousOn
  obtain ⟨q,hq⟩:=tile_near ((c:ℂ)*w)
  have off:q∉V:=by
    intro qv
    have d:=dist_triangle ((c:ℂ)*w) (center q) 0
    rw [dist_zero_right,dist_zero_right,dilate_norm c cp.le,center_norm] at d
    linarith only [d,tile_bound hq,far,bound q qv]
  have endpt:q∈wholeShadow (dilate c K):=⟨_,⟨_,kw,rfl⟩,hq⟩
  exact disjoint_left.mpr fun _ h=>escape_via_continuum dom incl path
    (separated_scaled_shadows cp room sep) h ⟨q,off,endpt⟩
#print axioms buffered_escape_excludes
end KiwiLean.R398.Arm.Transform.Stop.Peel
