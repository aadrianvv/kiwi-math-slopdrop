import KiwiLean.R404.TriangularShortcutVoronoiPaths
import Mathlib.Algebra.Order.Round

/-! R404 SHORTCUTS §5: all points of a literal Voronoi tile are within
two-thirds of a mesh of its center. Two distinct closed tiles may touch
only when their centers are literal triangular neighbors. -/

noncomputable section

open Set Metric SimpleGraph

namespace KiwiLean.R404.Triangular

private theorem scaledEquilateral_coord_zero (R : ℝ) (z : Site) :
    scaledEquilateral R z 0 = R⁻¹*((z.1:ℝ)+(z.2:ℝ)/2) := by
  simp [scaledEquilateral,equilateral,PiLp.smul_apply,smul_eq_mul]

private theorem scaledEquilateral_coord_one (R : ℝ) (z : Site) :
    scaledEquilateral R z 1 = R⁻¹*(Real.sqrt 3*(z.2:ℝ)/2) := by
  simp [scaledEquilateral,equilateral,PiLp.smul_apply,smul_eq_mul]

private theorem equilateral_norm_sq_coords (u : PhysicalPlane) :
    ‖u‖^2 = (u 0)^2+(u 1)^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]

theorem exists_equilateral_center_near (u : PhysicalPlane) {R : ℝ} (hR : 0 < R) :
    ∃ z : Site, dist u (scaledEquilateral R z) ≤ (2/3 : ℝ) * R⁻¹ := by
  let c := Real.sqrt 3
  have hc : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have hc2 : c^2 = 3 := Real.sq_sqrt (by norm_num)
  let v := 2*R*(u 1)/c
  let b := round v
  let w := R*(u 0)-(b:ℝ)/2
  let a := round w
  let z : Site := (a,b)
  have hb : |v-(b:ℝ)| ≤ 1/2 := abs_sub_round v
  have ha : |w-(a:ℝ)| ≤ 1/2 := abs_sub_round w
  have ha2 : (w-(a:ℝ))^2 ≤ (1/2 : ℝ)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr ha
  have hb2 : (v-(b:ℝ))^2 ≤ (1/2 : ℝ)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hb
  have h0 : R*((u-scaledEquilateral R z) 0) = w-(a:ℝ) := by
    change R*(u 0-scaledEquilateral R z 0) = _
    rw [scaledEquilateral_coord_zero]
    dsimp [w,z]
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
    ring
  have h1 : R*((u-scaledEquilateral R z) 1) = c/2*(v-(b:ℝ)) := by
    change R*(u 1-scaledEquilateral R z 1) = _
    rw [scaledEquilateral_coord_one]
    dsimp only [z,Prod.snd]
    change R*(u 1-R⁻¹*(c*(b:ℝ)/2)) = _
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
    dsimp only [v]
    field_simp [hc.ne']
  have he : (R*dist u (scaledEquilateral R z))^2 = (w-(a:ℝ))^2+3/4*(v-(b:ℝ))^2 := by
    rw [dist_eq_norm,mul_pow,equilateral_norm_sq_coords,mul_add,← mul_pow,← mul_pow,h0,h1,mul_pow,div_pow,hc2]
    norm_num
  have hNear : R*dist u (scaledEquilateral R z) ≤ 2/3 := by
    refine (sq_le_sq₀ (mul_nonneg hR.le dist_nonneg) (by norm_num)).mp ?_
    rw [he]
    linarith only [ha2,hb2]
  refine ⟨z,?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀ hR,mul_comm]
  exact hNear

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
    adjacent 0 u := by
  rcases u with ⟨a,b⟩
  rw [euclideanRadius_sq] at h
  have hz : a^2+a*b+b^2 < (2:ℤ) := by exact_mod_cast h
  have h₁ : 3*a^2 ≤ 4*(a^2+a*b+b^2) := by nlinarith only [sq_nonneg (a+2*b)]
  have h₂ : 3*b^2 ≤ 4*(a^2+a*b+b^2) := by nlinarith only [sq_nonneg (2*a+b)]
  have hsmall (i : ℤ) (hi : 3*i^2 < 8) : -1 ≤ i ∧ i ≤ 1 := by
    constructor
    · by_contra! h'
      have H : 0 ≤ (i+2)*(i-2) := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      nlinarith only [hi,H]
    · by_contra! h'
      have H : 0 ≤ (i+2)*(i-2) := mul_nonneg (by omega) (by omega)
      nlinarith only [hi,H]
  obtain ⟨ha,ha'⟩ := hsmall a (by linarith only [h₁,hz])
  obtain ⟨hb,hb'⟩ := hsmall b (by linarith only [h₂,hz])
  interval_cases a <;> interval_cases b
  all_goals try (norm_num at hz)
  all_goals try (norm_num at hu)
  all_goals norm_num [adjacent]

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
