import KiwiLean.R404.Dec23TwoColorDrawings
import Mathlib.Geometry.Euclidean.Triangle

/-! The midpoint of a genuine hex face sees exactly its two incident tiles.
In particular the two unwitnessed exterior colors can never create a
third possible terminal cell for a compact annular crossing. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Metric
open scoped Topology

theorem drawn_midpoint (R:ℝ)(a b:Site):
    drawMap R (edgePoint a b (1/2))=midpoint ℝ (scaled R a) (scaled R b):=by
  rw [drawMap_edge,midpoint,AffineMap.lineMap_apply_module']
  simp only [one_div,invOf_eq_inv,add_comm]

theorem midpoint_only_two {R:ℝ}(rp:0 < R){a b j:Site}(h:adjacent a b):
    midpoint ℝ (scaled R a) (scaled R b)∈tile R j ↔ j=a ∨ j=b:=by
  let m:=midpoint ℝ (scaled R a) (scaled R b)
  have length:dist (scaled R a) (scaled R b)=R⁻¹:=by
    rw [dist_comm,dist_scaled_eq rp,euclideanRadius_sub_of_adjacent h,one_div]
  have la:dist m (scaled R a)=R⁻¹/2:=by
    dsimp only [m]
    rw [dist_midpoint_left,Real.norm_two,length];ring
  have lb:dist m (scaled R b)=R⁻¹/2:=by
    dsimp only [m]
    rw [dist_midpoint_right,Real.norm_two,length];ring
  constructor
  · intro p
    by_contra! no
    have d:dist (scaled R j) m≤R⁻¹/2:=by
      rw [dist_comm,←la]; exact p a
    have ca:=equilateral_centers_separated rp no.1
    have cb:=equilateral_centers_separated rp no.2
    have pos:=inv_pos.mpr rp
    have A:=(sq_le_sq₀ pos.le dist_nonneg).mpr ca
    have B:=(sq_le_sq₀ pos.le dist_nonneg).mpr cb
    have C:=(sq_le_sq₀ dist_nonneg (by positivity:R⁻¹/2≥0)).mpr d
    have eq:=EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      (scaled R j) (scaled R a) (scaled R b)
    rw [length] at eq
    change _ = 2*(dist (scaled R j) m ^ 2+(R⁻¹/2)^2) at eq
    nlinarith only [eq,A,B,C,sq_pos_of_pos pos]
  rintro (rfl|rfl)
  · exact half_mesh_closedBall_subset_tile rp _ (le_of_eq la)
  exact half_mesh_closedBall_subset_tile rp _ (le_of_eq lb)

#print axioms drawn_midpoint
#print axioms midpoint_only_two
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end

