import KiwiLean.R404.TriangularShortcutVoronoiPaths
import KiwiLean.R404.Dec24GPSVoronoiRound
import KiwiLean.R404.Dec24GPSVoronoiUnit

/-! R404 SHORTCUTS §5: all points of a literal Voronoi tile are within
two-thirds of a mesh of its center. Two distinct closed tiles may touch
only when their centers are literal triangular neighbors. -/

noncomputable section

open Set Metric SimpleGraph

namespace KiwiLean.R404.Triangular

theorem exists_equilateral_center_near (u : PhysicalPlane) {R : ℝ} (hR : 0 < R) :
    ∃ z : Site, dist u (scaledEquilateral R z) ≤ (2/3 : ℝ) * R⁻¹ := FiniteHexChart.exists_equilateral_center_near u hR

theorem dist_to_equilateralVoronoi_center_le {R : ℝ} (hR : 0 < R) {x : Site} {u : PhysicalPlane}
    (hu : u ∈ equilateralVoronoiTile R x) :
    dist u (scaledEquilateral R x) ≤ (2/3 : ℝ)*R⁻¹ := by
  obtain ⟨y,hy⟩ := exists_equilateral_center_near u hR
  exact (hu y).trans hy

theorem isClosed_equilateralVoronoiTile (R : ℝ) (x : Site) : IsClosed (equilateralVoronoiTile R x) := by
  have H : equilateralVoronoiTile R x =
      ⋂ y : Site, {u | dist u (scaledEquilateral R x) ≤ dist u (scaledEquilateral R y)} := by
    ext z
    simp [equilateralVoronoiTile]
  rw [H]
  exact isClosed_iInter (fun _ => isClosed_le (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const))

private theorem site_adjacent_zero_of_sq_lt_two {u : Site} (hu : u ≠ 0) (h : euclideanRadius u^2 < 2) :
    adjacent 0 u := FiniteHexChart.site_adjacent_zero_of_sq_lt_two hu h

theorem adjacent_of_equilateralVoronoiTiles_intersection {R : ℝ} (hR : 0 < R) {x y : Site}
    (hxy : x ≠ y) {u : PhysicalPlane} (hx : u ∈ equilateralVoronoiTile R x)
    (hy : u ∈ equilateralVoronoiTile R y) : adjacent x y := by
  have hDist := dist_triangle (scaledEquilateral R y) u (scaledEquilateral R x)
  rw [dist_comm (scaledEquilateral R y) u,dist_scaledEquilateral_eq hR] at hDist
  have hBound : euclideanRadius (y-x)/R ≤ (4/3 : ℝ)*R⁻¹ := by
    linarith only [hDist,dist_to_equilateralVoronoi_center_le hR hx,dist_to_equilateralVoronoi_center_le hR hy]
  have hRad : euclideanRadius (y-x) ≤ 4/3 := (div_le_div_iff_of_pos_right hR).mp
    (by simpa only [div_eq_mul_inv] using hBound)
  have hSq := (sq_le_sq₀ (show 0 ≤ euclideanRadius (y-x) from norm_nonneg _) (by norm_num)).mpr hRad
  have hAdj := site_adjacent_zero_of_sq_lt_two (sub_ne_zero.mpr hxy.symm)
    (show euclideanRadius (y-x)^2 < 2 by nlinarith only [hSq])
  simp only [adjacent,Prod.fst_zero,Prod.snd_zero,Prod.fst_sub,Prod.snd_sub,sub_zero,add_zero] at hAdj
  unfold adjacent
  exact hAdj.imp (fun ⟨H,K⟩ => ⟨H,sub_eq_zero.mp K⟩)
    (fun h => h.imp (fun ⟨H,K⟩ => ⟨sub_eq_zero.mp H,K⟩)
      (fun ⟨H,K⟩ => ⟨by linarith only [H],K⟩))

#print axioms exists_equilateral_center_near
#print axioms adjacent_of_equilateralVoronoiTiles_intersection

end KiwiLean.R404.Triangular
