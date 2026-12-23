import KiwiLean.R404.Dec23GPSLocalTileFacts
import KiwiLean.R404.Dec23GPSQuadRusso
import KiwiLean.R404.TriangularReservoirScale

/-! Quadratic site count for every fixed actual charted quad. No smooth
sides, boundary-length bound or lattice approximation hypothesis. -/
noncomputable section
open Real Set Metric
open scoped Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSQuad

theorem quad_mesh_count (Q : Quad Plane) : ∃ K : ℝ, 0<K ∧
    ∀ {R : ℝ} (rp : 0<R),1≤R → ((around rp Q).card:ℝ)≤K*R^2 := by
  have HC : IsCompact (rectangle Q) := coe_rectK Q ▸ (rectK Q).isCompact
  obtain ⟨B,hB⟩ := HC.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  let L := 2*(max B 0 + 1)
  have Lp : 0<L := by dsimp [L]; linarith only [le_max_right B 0]
  refine ⟨(2*L+1)^2,by positivity,?_⟩
  intro R rp r1
  let n : ℕ := ⌊L*R⌋₊
  have sub : ((around rp Q : Finset Site) : Set Site) ⊆ boxAround 0 n := by
    intro i hi
    obtain ⟨u,uq,ut⟩ : (rectangle Q ∩ tile R i).Nonempty := by
      simpa only [Finset.mem_coe,around,Set.Finite.mem_toFinset,mem_ofPred_eq] using hi
    have d := dist_to_equilateralVoronoi_center_le rp ut
    have hu : ‖u‖≤B := hB u uq
    have H := dist_triangle (scaled R i) u 0
    rw [dist_zero_right,dist_zero_right,dist_comm (scaled R i) u,norm_scaled_eq rp] at H
    have inv : R⁻¹≤1 := (inv_le_one₀ rp).mpr r1
    have s : euclideanRadius i / R≤ max B 0 + 1 :=
      by nlinarith only [H,d,hu,le_max_left B 0,inv]
    have w : (siteRadius i:ℝ)≤L*R := (latticeRadius_le_twice_euclidean i).trans (by
      have c := (div_le_iff₀ rp).mp s;dsimp [L];linarith only [c])
    have m : siteRadius i≤n := Nat.le_floor w
    simpa [boxAround,latticeDist] using m
  have card := Set.ncard_le_ncard sub (finite_boxAround 0 n)
  rw [Set.ncard_coe_finset,ncard_boxAround] at card
  have s : ((around rp Q).card:ℝ)≤(2*(n:ℝ)+1)^2 := by exact_mod_cast card
  have lo : (n:ℝ)≤L*R := Nat.floor_le (mul_nonneg Lp.le rp.le)
  calc ((around rp Q).card:ℝ) ≤ (2*(n:ℝ)+1)^2 := s
       _ ≤ ((2*L+1)*R)^2 := pow_le_pow_left₀ (by positivity) (by nlinarith only [lo,r1]) 2
       _ = (2*L+1)^2 * R^2 := mul_pow _ _ _
#print axioms quad_mesh_count
end KiwiLean.R404.Triangular.GPSPlane
