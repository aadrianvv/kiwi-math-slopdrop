import KiwiLean.R404.TriangularEuclideanCutoffCells

/-! Rounding estimates in the triangular basis and the equilateral
physical chart. The nearest-neighbor comparison is uniform also
when two marks round to the same site. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Classical Real BigOperators Topology

namespace KiwiLean.R404.Triangular

def latticeCoordinates (x : Site) : ℝ × ℝ := ((x.1:ℝ),(x.2:ℝ))

def roundedCoordinates (R : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  R⁻¹ • latticeCoordinates (latticeFloorSite R z)

def equilateralCoordinates (z : ℝ × ℝ) : PhysicalPlane :=
  z.1 • equilateral ((1,0) : Site) + z.2 • equilateral ((0,1) : Site)

theorem equilateralCoordinates_lattice (x : Site) :
    equilateralCoordinates (latticeCoordinates x) = equilateral x := by
  ext i
  fin_cases i <;>
    simp [equilateralCoordinates,latticeCoordinates,equilateral,PiLp.add_apply,PiLp.smul_apply] <;> ring

theorem equilateralCoordinates_smul (t : ℝ) (z : ℝ × ℝ) :
    equilateralCoordinates (t • z) = t • equilateralCoordinates z := by
  simp [equilateralCoordinates,smul_add,mul_smul]

theorem equilateralCoordinates_sub (z w : ℝ × ℝ) :
    equilateralCoordinates (z-w) = equilateralCoordinates z-equilateralCoordinates w := by
  simp only [equilateralCoordinates,Prod.fst_sub,Prod.snd_sub,sub_smul]
  abel

theorem equilateralCoordinates_zero : equilateralCoordinates 0 = 0 := by
  simp [equilateralCoordinates]

theorem continuous_equilateralCoordinates : Continuous equilateralCoordinates := by
  unfold equilateralCoordinates
  fun_prop

theorem equilateralCoordinates_injective : Function.Injective equilateralCoordinates := by
  intro z w h
  have H (i : Fin 2) := congrArg (fun x : PhysicalPlane => x i) h
  have H0 := H 0
  have H1 := H 1
  simp [equilateralCoordinates,equilateral,PiLp.add_apply,PiLp.smul_apply] at H0 H1
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have he : z.2=w.2 := by nlinarith only [H1,hs]
  exact Prod.ext (by linarith only [H0,he]) he

theorem norm_equilateralCoordinates_le (z : ℝ × ℝ) :
    ‖equilateralCoordinates z‖ ≤ 2*‖z‖ := by
  have h₁ : euclideanRadius ((1,0) : Site) = 1 := by
    have H := euclideanRadius_sq ((1,0) : Site)
    have hN : 0 ≤ euclideanRadius ((1,0) : Site) := norm_nonneg _
    norm_num at H
    rcases H with H|H
    · exact H
    · linarith only [H,hN]
  have h₂ : euclideanRadius ((0,1) : Site) = 1 := by
    have H := euclideanRadius_sq ((0,1) : Site)
    have hN : 0 ≤ euclideanRadius ((0,1) : Site) := norm_nonneg _
    norm_num at H
    rcases H with H|H
    · exact H
    · linarith only [H,hN]
  unfold equilateralCoordinates
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,show ‖equilateral ((1,0) : Site)‖=1 from h₁,
    show ‖equilateral ((0,1) : Site)‖=1 from h₂,mul_one,mul_one,Prod.norm_def]
  exact (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (by ring)

theorem latticeFloorSite_zero (R : ℝ) : latticeFloorSite R 0 = 0 := by
  simp [latticeFloorSite]

theorem latticeCoordinates_zero : latticeCoordinates 0 = 0 := by
  simp [latticeCoordinates]

theorem roundedCoordinates_zero (R : ℝ) : roundedCoordinates R 0 = 0 := by
  simp [roundedCoordinates,latticeFloorSite_zero,latticeCoordinates_zero]

theorem dist_latticeCoordinates (x y : Site) :
    dist (latticeCoordinates x) (latticeCoordinates y) = (latticeDist x y:ℝ) := by
  simp only [latticeCoordinates,Prod.dist_eq,Real.dist_eq,latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub,
    Nat.cast_max,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
  rw [abs_sub_comm (x.1:ℝ),abs_sub_comm (x.2:ℝ)]

theorem norm_latticeCoordinates (x : Site) :
    ‖latticeCoordinates x‖ = (siteRadius x:ℝ) := by
  rw [← dist_zero_right,← latticeCoordinates_zero,dist_latticeCoordinates,latticeDist,
    zero_sub,siteRadius]
  simp [siteRadius]

theorem dist_scaledCoordinates {R : ℝ} (hR : 0 < R) (x y : Site) :
    dist (R⁻¹ • latticeCoordinates x) (R⁻¹ • latticeCoordinates y) = (latticeDist x y:ℝ)/R := by
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),
    ← dist_eq_norm,dist_latticeCoordinates,div_eq_inv_mul]

private theorem floorCoordinate_dist_le {R : ℝ} (hR : 0 < R) (z : ℝ) :
    dist (R⁻¹ * (⌊R*z⌋:ℝ)) z ≤ 1/R := by
  have h₁ : (⌊R*z⌋:ℝ)/R ≤ z := (div_le_iff₀ hR).mpr (by simpa only [mul_comm] using Int.floor_le (R*z))
  have h₂ : z < ((⌊R*z⌋:ℝ)+1)/R := (lt_div_iff₀ hR).mpr
    (by simpa only [mul_comm] using Int.lt_floor_add_one (R*z))
  rw [Real.dist_eq,← div_eq_inv_mul,abs_of_nonpos (sub_nonpos.mpr h₁),add_div] at *
  linarith only [h₂]

theorem dist_roundedCoordinates_le {R : ℝ} (hR : 0 < R) (z : ℝ × ℝ) :
    dist (roundedCoordinates R z) z ≤ 1/R := by
  unfold roundedCoordinates latticeCoordinates latticeFloorSite
  rw [Prod.dist_eq,max_le_iff]
  exact ⟨floorCoordinate_dist_le hR _,floorCoordinate_dist_le hR _⟩

theorem dist_scaledEquilateral_floor_le {R : ℝ} (hR : 0 < R) (z : ℝ × ℝ) :
    dist (scaledEquilateral R (latticeFloorSite R z)) (equilateralCoordinates z) ≤ 2/R := by
  rw [scaledEquilateral,← equilateralCoordinates_lattice,← equilateralCoordinates_smul,
    dist_eq_norm,← equilateralCoordinates_sub,← show (2:ℝ)*(1/R)=2/R by ring]
  exact (norm_equilateralCoordinates_le _).trans
    (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact dist_roundedCoordinates_le hR z)
      (by norm_num))

theorem tendsto_roundedCoordinates (z : ℝ × ℝ) :
    Tendsto (fun R : ℝ => roundedCoordinates R z) atTop (𝓝 z) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (g := fun R : ℝ => 1/R) (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact dist_roundedCoordinates_le hR z
  · simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0))

theorem tendsto_scaledEquilateral_floor (z : ℝ × ℝ) :
    Tendsto (fun R : ℝ => scaledEquilateral R (latticeFloorSite R z)) atTop (𝓝 (equilateralCoordinates z)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (g := fun R : ℝ => 2/R) (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact dist_scaledEquilateral_floor_le hR z
  · simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).const_mul 2

theorem dist_coordinates_le_rounding {R : ℝ} (hR : 0 < R) (z w : ℝ × ℝ) :
    dist z w ≤ 2*((1+(latticeDist (latticeFloorSite R z) (latticeFloorSite R w):ℝ))/R) := by
  have H := dist_triangle4 z (roundedCoordinates R z) (roundedCoordinates R w) w
  rw [dist_comm z (roundedCoordinates R z)] at H
  have H₀ := dist_roundedCoordinates_le hR z
  have H₁ := dist_roundedCoordinates_le hR w
  have H₂ : dist (roundedCoordinates R z) (roundedCoordinates R w) =
      (latticeDist (latticeFloorSite R z) (latticeFloorSite R w):ℝ)/R := dist_scaledCoordinates hR _ _
  rw [H₂] at H
  rw [add_div,mul_add]
  nlinarith only [H,H₀,H₁,div_nonneg (Nat.cast_nonneg (α := ℝ) (latticeDist
    (latticeFloorSite R z) (latticeFloorSite R w))) hR.le]

theorem tendsto_latticeDist_floor_scale (z w : ℝ × ℝ) :
    Tendsto (fun R : ℝ => (1+(latticeDist (latticeFloorSite R z) (latticeFloorSite R w):ℝ))/R)
      atTop (𝓝 (dist z w)) := by
  have H := (tendsto_roundedCoordinates z).dist (tendsto_roundedCoordinates w)
  have HInv : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0))
  rw [← add_zero (dist z w)]
  refine (H.add HInv).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [show dist (roundedCoordinates R z) (roundedCoordinates R w) =
    (latticeDist (latticeFloorSite R z) (latticeFloorSite R w):ℝ)/R from dist_scaledCoordinates hR _ _,
    add_comm,← add_div]

#print axioms dist_coordinates_le_rounding
#print axioms tendsto_latticeDist_floor_scale

end KiwiLean.R404.Triangular

