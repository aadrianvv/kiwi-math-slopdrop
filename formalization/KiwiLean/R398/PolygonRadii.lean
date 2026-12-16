import KiwiLean.R398.PolygonDomain
import KiwiLean.R398.ArmRadius

/-! Quantitative conformal-radius comparison for the digitized polygon.
The inner inclusion uses the verified digital segment walk; membership
of a tile center is not inferred just from the nearby continuous point.
The monotonicity and homogeneity of radius are used on the actual
Voronoi union and the actual planar polygon. -/

namespace KiwiLean.R398

open Set Metric Real
open KiwiLean.R404.Triangular
open scoped RealInnerProductSpace
noncomputable section

def fromComplex (z : ℂ) : Plane := WithLp.toLp 2 ![z.re,z.im]

@[simp] theorem fromComplex_asComplex (v : Plane) : fromComplex (Arm.asComplex v) = v := by
  ext i
  fin_cases i <;> simp [fromComplex,Arm.asComplex]

@[simp] theorem asComplex_fromComplex (z : ℂ) : Arm.asComplex (fromComplex z) = z := by
  apply Complex.ext <;> simp [fromComplex,Arm.asComplex]

@[simp] theorem fromComplex_zero : fromComplex 0 = 0 := by
  ext i
  fin_cases i <;> simp [fromComplex]

theorem fromComplex_scale (c : ℝ) (z : ℂ) :
    fromComplex ((c:ℂ)*z) = c • fromComplex z := by
  ext i
  fin_cases i <;> simp [fromComplex,Complex.mul_re,Complex.mul_im]

theorem norm_fromComplex (z : ℂ) : ‖fromComplex z‖ = ‖z‖ := by
  rw [← Arm.asComplex_norm,asComplex_fromComplex]

theorem isometry_fromComplex : Isometry fromComplex := by
  apply Isometry.of_dist_eq
  intro z w
  rw [← Arm.asComplex_dist,asComplex_fromComplex,asComplex_fromComplex]

def complexPolygon (n : ℕ) (u : Dir n → ℝ) : Set ℂ := fromComplex ⁻¹' netPolygon n u

theorem isOpen_complexPolygon (n : ℕ) (u : Dir n → ℝ) : IsOpen (complexPolygon n u) := by
  have he : complexPolygon n u = ⋂ i, {z : ℂ | project (angle n i) (fromComplex z) < u i} := by
    ext z
    simp [complexPolygon,netPolygon]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_lt _ continuous_const
  exact continuous_const.inner isometry_fromComplex.continuous

theorem dilate_complexPolygon {c : ℝ} (hc : 0 < c) (n : ℕ) (u : Dir n → ℝ) :
    Arm.dilate c (complexPolygon n u) = complexPolygon n (fun i => c*u i) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩ i
    rw [fromComplex_scale,project_smul]
    exact mul_lt_mul_of_pos_left (hw i) hc
  · intro hz
    let w : ℂ := ((c⁻¹:ℝ):ℂ)*z
    refine ⟨w,?_,?_⟩
    · intro i
      unfold w
      rw [fromComplex_scale,project_smul,inv_mul_lt_iff₀ hc]
      exact hz i
    · dsimp [w]
      rw [Complex.ofReal_inv,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc.ne')]

private theorem tile_dist {z : ℂ} {s : Site} (h : z ∈ Arm.tile s) :
    ‖equilateral s-fromComplex z‖ ≤ 1 ∧ ‖fromComplex z-equilateral s‖ ≤ 1 := by
  have h₁ := Arm.tile_bound h
  have h₂ : ‖fromComplex z-equilateral s‖ ≤ 1 := by
    rw [← dist_eq_norm,← Arm.asComplex_dist,asComplex_fromComplex]
    exact h₁
  exact ⟨by rwa [norm_sub_rev],h₂⟩

theorem complexPolygon_subset_tileRegion {n : ℕ} {u : Dir n → ℝ} (hu : ∀ i, 3 ≤ u i) :
    complexPolygon n (fun i => u i-4) ⊆ Arm.tileRegion (polygonDomain n u) := by
  apply interior_maximal _ (isOpen_complexPolygon n _)
  intro z hz
  obtain ⟨s,hs⟩ := Arm.tile_near z
  have hm : s ∈ polygonDomain n u := by
    apply interior_center_mem_polygonDomain hu
    intro i
    have hp := hz i
    have hh := projectsClose i (equilateral s) (fromComplex z)
    linarith [(tile_dist hs).1]
  exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hm,hs⟩⟩

theorem tileRegion_subset_complexPolygon (n : ℕ) (u : Dir n → ℝ) :
    Arm.tileRegion (polygonDomain n u) ⊆ complexPolygon n (fun i => u i+2) := by
  intro z hz i
  have hh := interior_subset hz
  obtain ⟨s,hh⟩ := mem_iUnion.mp hh
  obtain ⟨hs,ht⟩ := mem_iUnion.mp hh
  have hp := polygonDomain_subset n u hs i
  have hb := projectsClose i (fromComplex z) (equilateral s)
  linarith [(tile_dist ht).2]

theorem complexPolygon_mono {n : ℕ} {u v : Dir n → ℝ} (h : ∀ i, u i ≤ v i) :
    complexPolygon n u ⊆ complexPolygon n v := fun _ hz i => (hz i).trans_le (h i)

theorem ball_subset_complexPolygon {n : ℕ} {a : ℝ} {u : Dir n → ℝ} (h : ∀ i, a ≤ u i) :
    ball (0:ℂ) a ⊆ complexPolygon n u := by
  intro z hz i
  rw [mem_ball,dist_zero_right] at hz
  exact (project_le_norm _ _).trans_lt ((norm_fromComplex z).trans_lt (hz.trans_le (h i)))

theorem complexPolygon_subset_closedBall {n : ℕ} (hn : 2 ≤ n) {a : ℝ} {u : Dir n → ℝ}
    (h : ∀ i, u i ≤ a) : complexPolygon n u ⊆ closedBall (0:ℂ) (a/shrink n) := by
  intro z hz
  rw [mem_closedBall,dist_zero_right,← norm_fromComplex]
  have hc : 0 < shrink n := lt_of_lt_of_le (by norm_num) (shrink_ge_half hn)
  apply (le_div_iff₀ hc).2
  obtain ⟨i,hi⟩ := exists_project_ge (n := n) (by omega) (fromComplex z)
  rw [mul_comm]
  exact (hi.trans_lt ((hz i).trans_le (h i))).le

def polygonCrad (n : ℕ) (t : Dir n → ℝ) : ℝ := Arm.crad (complexPolygon n t)

theorem polygonCrad_bounds {n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J)
    {t : Dir n → ℝ} (ht : ∀ i, 1/(J:ℝ) ≤ t i ∧ t i ≤ 1) :
    1/(J:ℝ) ≤ polygonCrad n t ∧ polygonCrad n t ≤ 2 := by
  have hc : 0 < shrink n := lt_of_lt_of_le (by norm_num) (shrink_ge_half hn)
  have he : 1/shrink n ≤ (2:ℝ) := (div_le_iff₀ hc).2 (by linarith [shrink_ge_half hn])
  exact Arm.crad_bounds (by positivity) (ball_subset_complexPolygon (fun i => (ht i).1))
    ((complexPolygon_subset_closedBall hn (fun i => (ht i).2)).trans (closedBall_subset_closedBall he))

theorem scaled_polygonRadius_bounds {n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J)
    {r b : ℝ} (hr : 8*(J:ℝ) ≤ r) (hb : b ∈ Icc (0:ℝ) 2)
    {t : Dir n → ℝ} (ht : ∀ i, 1/(J:ℝ) ≤ t i ∧ t i ≤ 1) :
    (r-4*(J:ℝ))*polygonCrad n t ≤ Arm.radius (polygonDomain n (fun i => r*t i+b)) ∧
      Arm.radius (polygonDomain n (fun i => r*t i+b)) ≤ (r+4*(J:ℝ))*polygonCrad n t := by
  have hJ' : (0:ℝ) < J := by positivity
  have h₁ : 0 < r-4*(J:ℝ) := by linarith
  have h₂ : 0 < r+4*(J:ℝ) := by linarith
  let P := complexPolygon n t
  let U := polygonDomain n (fun i => r*t i+b)
  have hP : P ⊆ closedBall (0:ℂ) (1/shrink n) :=
    complexPolygon_subset_closedBall hn (fun i => (ht i).2)
  have h0 : 0 ∈ P := ball_subset_complexPolygon (fun i => (ht i).1) (mem_ball_self (by positivity))
  have hmul (i : Dir n) : 1 ≤ (J:ℝ)*t i := by
    simpa only [mul_comm] using (div_le_iff₀ hJ').1 (ht i).1
  have hu (i : Dir n) : 3 ≤ r*t i+b := by
    have hti : 0 ≤ t i := (by positivity : 0 ≤ 1/(J:ℝ)).trans (ht i).1
    have h := mul_le_mul_of_nonneg_right hr hti
    have h' := hmul i
    linarith [hb.1]
  have hIn : Arm.dilate (r-4*(J:ℝ)) P ⊆ Arm.tileRegion U := by
    rw [dilate_complexPolygon h₁]
    apply Subset.trans _ (complexPolygon_subset_tileRegion hu)
    apply complexPolygon_mono
    intro i
    have h := hmul i
    nlinarith [hb.1]
  have hOut : Arm.tileRegion U ⊆ Arm.dilate (r+4*(J:ℝ)) P := by
    rw [dilate_complexPolygon h₂]
    apply (tileRegion_subset_complexPolygon _ _).trans
    apply complexPolygon_mono
    intro i
    have h := hmul i
    nlinarith [hb.2]
  have hBd := Arm.dilate_bound h₂ hP
  have hOrigin : 0 ∈ Arm.dilate (r-4*(J:ℝ)) P := ⟨0,h0,mul_zero _⟩
  have hInR := Arm.crad_mono hOrigin hIn (hOut.trans hBd)
  have hOutR := Arm.crad_mono (hIn hOrigin) hOut hBd
  rw [Arm.crad_scale h0 h₁ hP] at hInR
  rw [Arm.crad_scale h0 h₂ hP] at hOutR
  exact ⟨hInR,hOutR⟩

end
end KiwiLean.R398
