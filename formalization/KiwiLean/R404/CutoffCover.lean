import KiwiLean.R404.CutoffCellFrame

/-! # A fixed number of cells suffices uniformly in the mesh -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger GPSQuad Metric Snapshot
open scoped ENNReal NNReal Topology Classical

theorem quad_radius (Q : Quad Plane) :
    ∀ᶠ L : ℝ in atTop, ∀ (i : ℕ) (z : Site), z ∈ around (mesh_pos i) Q →
      (siteRadius z:ℝ) ≤ L*meshRadius i := by
  have HC : IsCompact (rectangle Q) := coe_rectK Q ▸ (rectK Q).isCompact
  obtain ⟨B,hB⟩ := HC.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  filter_upwards [eventually_ge_atTop (2*(max B 0 + 1))] with L lo
  intro i z hz
  let R := meshRadius i
  have rp : 0 < R := mesh_pos i
  have r1 : 1 ≤ R := by unfold R meshRadius;linarith [Nat.cast_nonneg (α:=ℝ) i]
  obtain ⟨u,uq,ut⟩ : (rectangle Q ∩ tile R z).Nonempty := by
    simpa only [around,Set.Finite.mem_toFinset,mem_ofPred_eq] using hz
  have d := dist_to_equilateralVoronoi_center_le rp ut
  have hu : ‖u‖ ≤ B := hB u uq
  have H := dist_triangle (scaled R z) u 0
  rw [dist_zero_right,dist_zero_right,dist_comm (scaled R z) u,norm_scaled_eq rp] at H
  have inv : R⁻¹ ≤ 1 := (inv_le_one₀ rp).mpr r1
  have s : euclideanRadius z / R ≤ max B 0 + 1 := by
    nlinarith only [H,d,hu,le_max_left B 0,inv]
  exact (latticeRadius_le_twice_euclidean z).trans (by
    linarith only [(div_le_iff₀ rp).mp s,mul_le_mul_of_nonneg_right lo rp.le])

theorem touch_cover (S : Finset Index) (x : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ γ : ℝ, 0 < γ → ∀ i : ℕ, touch S x i ⊆ cover L γ i := by
  have all := (eventually_all_finset S).mpr fun j _ => quad_radius (pad x j)
  filter_upwards [all] with L bounds
  intro γ gp i z hz
  obtain ⟨j,hj,hz⟩ := Finset.mem_biUnion.mp hz
  have high := (div_le_iff₀ gp).mp (Nat.le_ceil (L/γ))
  apply whole_covers
  have cast : (siteRadius z:ℝ) ≤ (↑⌈L/γ⌉₊:ℝ)*((↑⌊γ*meshRadius i⌋₊:ℝ)+1) := by
    calc
      _ ≤ L*meshRadius i := bounds j hj i z hz
      _ ≤ ↑⌈L/γ⌉₊*γ*meshRadius i := mul_le_mul_of_nonneg_right high (mesh_pos _).le
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity)
  exact_mod_cast cast

#print axioms touch_cover
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
