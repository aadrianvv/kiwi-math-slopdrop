import KiwiLean.R404.TriangularShortcutCompactLimit

/-! R404 SHORTCUTS §4: the paused equilateral polygonal interpolation is
inside the union of the literal closed Voronoi tiles of its vertices.
This proves the discrete-to-tile direction used to transfer a path
with positive quad margins to an actual open-tile crossing. -/

noncomputable section

open Set Metric SimpleGraph

namespace KiwiLean.R404.Triangular

/-- Literal closed equilateral Voronoi tile. This definition includes
tie points and does not replace the tiles by a coarse geometric disk. -/
def equilateralVoronoiTile (R : ℝ) (x : Site) : Set PhysicalPlane :=
  {u | ∀ y : Site, dist u (scaledEquilateral R x) ≤ dist u (scaledEquilateral R y)}

def openEquilateralTiles (R : ℝ) (ω : Config) : Set PhysicalPlane :=
  ⋃ x ∈ openSites ω, equilateralVoronoiTile R x

theorem center_mem_equilateralVoronoiTile (R : ℝ) (x : Site) :
    scaledEquilateral R x ∈ equilateralVoronoiTile R x := by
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
    R⁻¹ ≤ dist (scaledEquilateral R x) (scaledEquilateral R y) := by
  rw [dist_scaledEquilateral_eq hR,← one_div]
  exact div_le_div_of_nonneg_right (euclideanRadius_ge_one_of_ne_zero (sub_ne_zero.mpr h)) hR.le

theorem half_mesh_closedBall_subset_equilateralVoronoiTile {R : ℝ} (hR : 0 < R) (x : Site) :
    closedBall (scaledEquilateral R x) (R⁻¹/2) ⊆ equilateralVoronoiTile R x := by
  intro u hu y
  change dist u (scaledEquilateral R x) ≤ R⁻¹/2 at hu
  by_cases h : x = y
  · rw [h]
  · have H := dist_triangle (scaledEquilateral R x) u (scaledEquilateral R y)
    rw [dist_comm (scaledEquilateral R x) u] at H
    exact (show dist u (scaledEquilateral R x) ≤ dist u (scaledEquilateral R y) by
      linarith only [H,hu,equilateral_centers_separated hR h])

theorem segment_step_mem_equilateralVoronoiTiles {R : ℝ} (hR : 0 < R)
    {x y : Site} (h : adjacent x y) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    scaledEquilateral R x+r • (scaledEquilateral R y-scaledEquilateral R x) ∈
      equilateralVoronoiTile R x ∪ equilateralVoronoiTile R y := by
  let X := scaledEquilateral R x
  let Y := scaledEquilateral R y
  have hXY : dist Y X = R⁻¹ := by
    rw [dist_scaledEquilateral_eq hR,euclideanRadius_sub_of_adjacent h,one_div]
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
  · apply Or.inl (half_mesh_closedBall_subset_equilateralVoronoiTile hR x _)
    change dist p X ≤ R⁻¹/2
    rw [h₁,div_eq_mul_inv,mul_comm (R⁻¹ : ℝ)]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using H) (inv_nonneg.mpr hR.le)
  · apply Or.inr (half_mesh_closedBall_subset_equilateralVoronoiTile hR y _)
    change dist p Y ≤ R⁻¹/2
    rw [h₂,div_eq_mul_inv,mul_comm (R⁻¹ : ℝ)]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using (show 1-r ≤ 1/2 by linarith only [H]))
      (inv_nonneg.mpr hR.le)

theorem markedBoundedPath_mem_openEquilateralTiles {R : ℝ} (hR : 0 < R) {ω : Config}
    {x y : Site} (w : latticeWalkGraph.Walk x y)
    (hOpen : ∀ z ∈ w.support, z ∈ openSites ω)
    (J : ℕ) (a : ℕ → ℝ) (N : ℕ → ℕ) (t : ShortcutTime) :
    markedBoundedPath (equilateralPathVertices R w) w.length J a N t ∈ openEquilateralTiles R ω := by
  let f := equilateralPathVertices R w
  let W := shortcutPauseWeights f w.length J a N
  let τ := markedTravelTime w.length
  let i := pauseKnotIndex W τ w.length t.val
  have hW : ∀ i, 0 ≤ W i := shortcutPauseWeights_nonneg _ _ _ _ _
  have hτ : 0 < τ := markedTravelTime_pos _
  have hI : i ≤ w.length := pauseKnotIndex_le _ _ _ _
  have hArrival : pauseArrival W τ i ≤ t.val := pauseKnotIndex_arrived t.property.1
  change pausedPolygonalPath f w.length W τ t.val ∈ openEquilateralTiles R ω
  rcases hI.lt_or_eq with hi|hi
  · rw [pausedPolygonalPath_at_edge f hW hτ hi hArrival (pauseKnotIndex_next_not_arrived hi).le]
    have hAdj : adjacent (w.getVert i) (w.getVert (i+1)) := w.adj_getVert_succ hi
    have H := segment_step_mem_equilateralVoronoiTiles hR hAdj
      (pauseRamp_nonneg W τ i t.val) (pauseRamp_le_one W τ i t.val)
    exact H.elim
      (fun h => mem_iUnion₂.mpr ⟨_,hOpen _ (w.getVert_mem_support i),h⟩)
      (fun h => mem_iUnion₂.mpr ⟨_,hOpen _ (w.getVert_mem_support (i+1)),h⟩)
  · rw [hi] at hArrival
    rw [pausedPolygonalPath_after_arrival f _ hW hτ hArrival]
    exact mem_iUnion₂.mpr ⟨_,hOpen _ (w.getVert_mem_support w.length),center_mem_equilateralVoronoiTile _ _⟩

#print axioms half_mesh_closedBall_subset_equilateralVoronoiTile
#print axioms markedBoundedPath_mem_openEquilateralTiles

end KiwiLean.R404.Triangular
