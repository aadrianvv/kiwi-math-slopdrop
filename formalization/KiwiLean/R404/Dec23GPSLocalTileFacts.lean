import KiwiLean.R404.Dec23GPSPhysicalQuadEncoding
import KiwiLean.R404.Dec23EuclideanMaxRadius
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment

/-! Local plane geometry, reusing Kiwi's TriangularEuclideanArmConditioning,
TriangularShortcutVoronoiPaths/Neighbor formulas in the direct, literal
GPSPlane encoding. No imports from the macroscopic shortcut or arm priors.
The primitive tile, equilateral mesh, and closed-boundary convention are
unchanged. -/
noncomputable section
open Real Set Metric Function
open scoped Topology
namespace KiwiLean.R404.Triangular.GPSPlane
theorem equilateral_sub_eq (x y : Site) : equilateral (x-y) = equilateral x - equilateral y := by
  have he := equilateral_add (x-y) y
  rw [sub_add_cancel] at he
  exact eq_sub_iff_add_eq.mpr he.symm

theorem dist_scaled_eq {R : ℝ} (hR : 0 < R) (x y : Site) :
    dist (scaled R x) (scaled R y) = euclideanRadius (x-y)/R := by
  rw [scaled,scaled,dist_eq_norm,← smul_sub,← equilateral_sub_eq,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),div_eq_inv_mul]
  rfl

theorem norm_scaled_eq {R : ℝ} (hR : 0 < R) (x : Site) :
    ‖scaled R x‖ = euclideanRadius x/R := by
  rw [scaled,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),
    div_eq_inv_mul]
  rfl

theorem euclideanRadius_sub_of_adjacent {x y : Site} (h : adjacent x y) :
    euclideanRadius (y-x) = 1 := by
  obtain ⟨d,h | h⟩ := adjacent_has_unit_orientation h
  · rw [h,add_sub_cancel_left]
    exact euclideanRadius_unit d
  · have he : y - (y+unitStep d) = 0-unitStep d := by abel
    rw [h,he,euclideanRadius,equilateral_sub_eq]
    have hZ : equilateral 0 = 0 := norm_eq_zero.mp euclideanRadius_zero
    rw [hZ,zero_sub,norm_neg]
    exact euclideanRadius_unit d
theorem center_mem_tile (R : ℝ) (x : Site) :
    scaled R x ∈ tile R x := by
  intro y
  rw [dist_self]
  exact dist_nonneg

theorem euclideanRadius_ge_one_of_ne_zero {x : Site} (hx : x ≠ 0) : 1 ≤ euclideanRadius x := by
  let a := x.1
  let b := x.2
  have hQ : 0 < a^2+a*b+b^2 := by
    have H : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! h
      exact hx (Prod.ext h.1 h.2)
    rcases H with ha|hb
    · nlinarith only [sq_pos_of_ne_zero ha,sq_nonneg b,sq_nonneg (a+b)]
    · nlinarith only [sq_nonneg a,sq_pos_of_ne_zero hb,sq_nonneg (a+b)]
  have hQ₁ : 1 ≤ a^2+a*b+b^2 := by omega
  have hC : (1 : ℝ) ≤ (a:ℝ)^2+(a:ℝ)*(b:ℝ)+(b:ℝ)^2 := by exact_mod_cast hQ₁
  refine (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp ?_
  change (1 : ℝ)^2 ≤ euclideanRadius x^2
  rw [euclideanRadius_sq]
  simpa only [one_pow,a,b] using hC

theorem equilateral_centers_separated {R : ℝ} (hR : 0 < R) {x y : Site} (h : x ≠ y) :
    R⁻¹ ≤ dist (scaled R x) (scaled R y) := by
  rw [dist_scaled_eq hR,← one_div]
  exact div_le_div_of_nonneg_right (euclideanRadius_ge_one_of_ne_zero (sub_ne_zero.mpr h)) hR.le

theorem half_mesh_closedBall_subset_tile {R : ℝ} (hR : 0 < R) (x : Site) :
    closedBall (scaled R x) (R⁻¹/2) ⊆ tile R x := by
  intro u hu y
  change dist u (scaled R x) ≤ R⁻¹/2 at hu
  by_cases h : x = y
  · rw [h]
  · have H := dist_triangle (scaled R x) u (scaled R y)
    rw [dist_comm (scaled R x) u] at H
    exact (show dist u (scaled R x) ≤ dist u (scaled R y) by
      linarith only [H,hu,equilateral_centers_separated hR h])

theorem segment_step_mem_tiles {R : ℝ} (hR : 0 < R)
    {x y : Site} (h : adjacent x y) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    scaled R x+r • (scaled R y-scaled R x) ∈
      tile R x ∪ tile R y := by
  let X := scaled R x
  let Y := scaled R y
  have hXY : dist Y X = R⁻¹ := by
    rw [dist_scaled_eq hR,euclideanRadius_sub_of_adjacent h,one_div]
  let p := X+r • (Y-X)
  have h₁ : dist p X = r*R⁻¹ := by
    rw [dist_eq_norm]
    change ‖X+r • (Y-X)-X‖ = _
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,← dist_eq_norm,hXY]
  have h₂ : dist p Y = (1-r)*R⁻¹ := by
    rw [dist_eq_norm]
    change ‖X+r • (Y-X)-Y‖ = _
    rw [show X+r • (Y-X)-Y = (1-r) • (X-Y) by rw [sub_smul,one_smul,smul_sub r X Y,smul_sub r Y X]; abel]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr'),← dist_eq_norm,dist_comm X Y,hXY]
  rcases le_total r (1/2) with H|H
  · apply Or.inl (half_mesh_closedBall_subset_tile hR x _)
    change dist p X ≤ R⁻¹/2
    rw [h₁,div_eq_mul_inv,mul_comm (R⁻¹ : ℝ)]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using H) (inv_nonneg.mpr hR.le)
  · apply Or.inr (half_mesh_closedBall_subset_tile hR y _)
    change dist p Y ≤ R⁻¹/2
    rw [h₂,div_eq_mul_inv,mul_comm (R⁻¹ : ℝ)]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using (show 1-r ≤ 1/2 by linarith only [H]))
      (inv_nonneg.mpr hR.le)
private theorem scaled_coord_zero (R : ℝ) (z : Site) :
    scaled R z 0 = R⁻¹*((z.1:ℝ)+(z.2:ℝ)/2) := by
  simp [scaled,equilateral,PiLp.smul_apply,smul_eq_mul]

private theorem scaled_coord_one (R : ℝ) (z : Site) :
    scaled R z 1 = R⁻¹*(Real.sqrt 3*(z.2:ℝ)/2) := by
  simp [scaled,equilateral,PiLp.smul_apply,smul_eq_mul]

private theorem equilateral_norm_sq_coords (u : Plane) :
    ‖u‖^2 = (u 0)^2+(u 1)^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]

theorem exists_equilateral_center_near (u : Plane) {R : ℝ} (hR : 0 < R) :
    ∃ z : Site, dist u (scaled R z) ≤ (2/3 : ℝ) * R⁻¹ := by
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
  have h0 : R*((u-scaled R z) 0) = w-(a:ℝ) := by
    change R*(u 0-scaled R z 0) = _
    rw [scaled_coord_zero]
    dsimp [w,z]
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
    ring
  have h1 : R*((u-scaled R z) 1) = c/2*(v-(b:ℝ)) := by
    change R*(u 1-scaled R z 1) = _
    rw [scaled_coord_one]
    dsimp only [z,Prod.snd]
    change R*(u 1-R⁻¹*(c*(b:ℝ)/2)) = _
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
    dsimp only [v]
    field_simp [hc.ne']
  have he : (R*dist u (scaled R z))^2 = (w-(a:ℝ))^2+3/4*(v-(b:ℝ))^2 := by
    rw [dist_eq_norm,mul_pow,equilateral_norm_sq_coords,mul_add,← mul_pow,← mul_pow,h0,h1,mul_pow,div_pow,hc2]
    norm_num
  have hNear : R*dist u (scaled R z) ≤ 2/3 := by
    refine (sq_le_sq₀ (mul_nonneg hR.le dist_nonneg) (by norm_num)).mp ?_
    rw [he]
    linarith only [ha2,hb2]
  refine ⟨z,?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀ hR,mul_comm]
  exact hNear

theorem dist_to_equilateralVoronoi_center_le {R : ℝ} (hR : 0 < R) {x : Site} {u : Plane}
    (hu : u ∈ tile R x) :
    dist u (scaled R x) ≤ (2/3 : ℝ)*R⁻¹ := by
  obtain ⟨y,hy⟩ := exists_equilateral_center_near u hR
  exact (hu y).trans hy

theorem isClosed_tile (R : ℝ) (x : Site) : IsClosed (tile R x) := by
  have H : tile R x =
      ⋂ y : Site, {u | dist u (scaled R x) ≤ dist u (scaled R y)} := by
    ext z
    simp [tile]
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

theorem adjacent_of_tiles_intersection {R : ℝ} (hR : 0 < R) {x y : Site}
    (hxy : x ≠ y) {u : Plane} (hx : u ∈ tile R x)
    (hy : u ∈ tile R y) : adjacent x y := by
  have hDist := dist_triangle (scaled R y) u (scaled R x)
  rw [dist_comm (scaled R y) u,dist_scaled_eq hR] at hDist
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


theorem tile_compact {R : ℝ} (rp : 0<R) (i : Site) : IsCompact (tile R i) :=
  (isCompact_closedBall (scaled R i) ((2/3:ℝ)*R⁻¹)).of_isClosed_subset (isClosed_tile R i)
    (fun _ h => dist_to_equilateralVoronoi_center_le rp h)

theorem tile_star (R : ℝ) (i : Site) {z : Plane} (hz : z∈tile R i) :
    segment ℝ (scaled R i) z ⊆ tile R i := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t,ht,rfl⟩ j
  let c := scaled R i
  have H := dist_triangle z (AffineMap.lineMap c z t) (scaled R j)
  have D := hz j
  change dist z c ≤ dist z (scaled R j) at D
  rw [dist_right_lineMap,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)] at H
  rw [dist_comm z c] at D
  change dist (AffineMap.lineMap c z t) c ≤ _
  rw [dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg ht.1]
  nlinarith only [H,D]

theorem tile_preconnected (R : ℝ) (i : Site) : IsPreconnected (tile R i) := by
  have h : StarConvex ℝ (scaled R i) (tile R i) := starConvex_iff_segment_subset.mpr (fun {_} hz => tile_star R i hz)
  exact (h.isPathConnected (center_mem_tile R i)).isConnected.isPreconnected

theorem meeting_of_adjacent {R : ℝ} (rp : 0<R) {i j : Site} (h : adjacent i j) :
    (tile R i ∩ tile R j).Nonempty := by
  let c := scaled R i
  let d := scaled R j
  let m := AffineMap.lineMap c d (1/2:ℝ)
  have step : dist c d=R⁻¹ := by rw [dist_comm,dist_scaled_eq rp,euclideanRadius_sub_of_adjacent h,one_div]
  refine ⟨m,half_mesh_closedBall_subset_tile rp i ?_,half_mesh_closedBall_subset_tile rp j ?_⟩
  · change dist m c≤_;rw [dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),step];linarith
  · change dist m d≤_;rw [dist_lineMap_right,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1-1/2),step];linarith

#print axioms adjacent_of_tiles_intersection
#print axioms meeting_of_adjacent
end KiwiLean.R404.Triangular.GPSPlane
