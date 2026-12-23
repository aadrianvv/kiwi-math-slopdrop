import KiwiLean.R404.Dec23GPSFourRays

/-! Elementary triangular Voronoi geometry with collision-free names. These local primitives may be imported alongside
the full conformal peeling/barrier corpus without redeclaring an original constant. Proofs of separation and vertex
midpoints depend on no complex-analytic conformal chart construction. -/
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

private theorem gps_center_diff (x y : Site) :
    dist (center x) (center y) = euclideanRadius (x-y) := by
  rw [center_dist,dist_eq_norm,euclideanRadius]
  have h : equilateral (x-y) + equilateral y = equilateral x := by rw [← equilateral_add,sub_add_cancel]
  rw [eq_sub_iff_add_eq.mpr h]

theorem unit_distance {x y : Site} (e : adjacent x y) : dist (center x) (center y) = 1 := by
  obtain ⟨d,h|h⟩ := adjacent_has_unit_orientation e
  · rw [dist_comm,gps_center_diff,h,add_sub_cancel_left,euclideanRadius_unit]
  · rw [gps_center_diff,h,add_sub_cancel_left,euclideanRadius_unit]

theorem separated {x y : Site} (ne : x ≠ y) : 1 ≤ dist (center x) (center y) := by
  rw [gps_center_diff,← center_norm]
  exact GPSRays.separated_center (sub_ne_zero.mpr ne)

def middle (x y : Site) := (center x + center y)/2

theorem middle_tile {x y : Site} (e : adjacent x y) : middle x y ∈ tile x := by
  have eq : dist (middle x y) (center x) = 1/2 := by
    rw [dist_eq_norm,show middle x y - center x = (center y - center x)/2 by unfold middle;ring,
      norm_div,Complex.norm_ofNat,← dist_eq_norm,unit_distance (adjacent_symm e)]
  intro t
  rcases eq_or_ne x t with rfl|ne
  · exact le_rfl
  · have tr := dist_triangle (center x) (middle x y) (center t)
    rw [dist_comm (center x) (middle x y)] at tr
    linarith only [tr,eq,separated ne]

theorem center_tile (x : Site) : center x ∈ tile x := by
  intro t
  rw [dist_self]
  exact dist_nonneg

theorem affine_distances (x y v w : ℂ) (a b : ℝ) (ab : a+b=1) :
    dist (a • v + b • w) x ^ 2 - dist (a • v + b • w) y ^ 2 =
      a * (dist v x ^ 2 - dist v y ^ 2) + b * (dist w x ^ 2 - dist w y ^ 2) := by
  rw [show b = 1-a by linarith only [ab]]
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem tile_convex (s : Site) : Convex ℝ (tile s) := by
  intro v hv w hw a b ha hb ab t
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,← sub_nonpos,affine_distances _ _ _ _ _ _ ab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha
    (sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg (hv t) 2)))
    (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg (hw t) 2)))

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
