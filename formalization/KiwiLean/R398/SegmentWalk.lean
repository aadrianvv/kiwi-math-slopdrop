import KiwiLean.R398.PlanarProjection

/-! Digitize a segment by flooring its axial coordinates at a fine mesh.
Each mesh hop uses at most two unit edges. All sites stay within distance
three of the geometric segment, independently of its length. -/

namespace KiwiLean.R398

open Set Real
open KiwiLean.R404.Triangular
noncomputable section

theorem project_smul (θ c : ℝ) (x : Plane) :
    project θ (c • x) = c * project θ x := by
  exact real_inner_smul_right _ _ _

theorem project_add (θ : ℝ) (x y : Plane) :
    project θ (x+y) = project θ x + project θ y := by
  exact inner_add_right ..

private def axial (x y : ℝ) : Plane :=
  x • equilateral (1,0) + y • equilateral (0,1)

private theorem eq_axial (z : Site) : equilateral z = axial (z.1:ℝ) (z.2:ℝ) := by
  ext i
  fin_cases i <;> simp [axial,equilateral] <;> ring

private theorem axial_sub_smul (x y u v c : ℝ) :
    axial x y - c • axial u v = axial (x-c*u) (y-c*v) := by
  unfold axial
  rw [smul_add,smul_smul,smul_smul,sub_smul,sub_smul]
  abel

private theorem norm_axial_le (x y : ℝ) : ‖axial x y‖ ≤ |x|+|y| := by
  have h₁ : ‖equilateral (1,0)‖ = 1 := by
    have h := euclideanRadius_sq (1,0)
    change ‖equilateral (1,0)‖^2 = _ at h
    norm_num at h
    rcases h with h | h
    · exact h
    · linarith [norm_nonneg (equilateral (1,0))]
  have h₂ : ‖equilateral (0,1)‖ = 1 := by
    have h := euclideanRadius_sq (0,1)
    change ‖equilateral (0,1)‖^2 = _ at h
    norm_num at h
    rcases h with h | h
    · exact h
    · linarith [norm_nonneg (equilateral (0,1))]
  unfold axial
  simpa only [norm_smul,h₁,h₂,mul_one,Real.norm_eq_abs] using
    norm_add_le (x • equilateral (1,0)) (y • equilateral (0,1))

private theorem norm_equilateral_sub_smul_le (a b : Site) (t : ℝ) :
    ‖equilateral a - t • equilateral b‖ ≤
      |(a.1:ℝ)-t*(b.1:ℝ)|+|(a.2:ℝ)-t*(b.2:ℝ)| := by
  rw [eq_axial a,eq_axial b,axial_sub_smul]
  exact norm_axial_le _ _

private def roundedSite (z : Site) (t : ℝ) : Site :=
  (⌊t*(z.1:ℝ)⌋,⌊t*(z.2:ℝ)⌋)

private theorem roundedSite_zero (z : Site) : roundedSite z 0 = 0 := by simp [roundedSite]

private theorem roundedSite_one (z : Site) : roundedSite z 1 = z := by simp [roundedSite]

private theorem floor_dist_le_one (x : ℝ) : |(⌊x⌋:ℝ)-x| ≤ 1 := by
  have h := Int.floor_le x
  have h' := Int.lt_floor_add_one x
  rw [abs_of_nonpos (by linarith)]
  linarith

private theorem roundedSite_error (z : Site) (t : ℝ) :
    ‖equilateral (roundedSite z t)-t • equilateral z‖ ≤ 2 := by
  exact (norm_equilateral_sub_smul_le _ _ _).trans (by
    simp only [roundedSite]
    linarith [floor_dist_le_one (t*(z.1:ℝ)),floor_dist_le_one (t*(z.2:ℝ))])

private theorem abs_floor_sub_floor {x y : ℝ} (h : |x-y| ≤ 1) : |⌊x⌋-⌊y⌋| ≤ 1 := by
  have h₁ : ⌊x⌋ ≤ ⌊y⌋+1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith [(abs_le.mp h).2])
  have h₂ : ⌊y⌋ ≤ ⌊x⌋+1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith [(abs_le.mp h).1])
  exact abs_le.mpr ⟨by omega,by omega⟩

private theorem axis_hop {u v : Site} (h₁ : |v.1-u.1| ≤ 1) (h₂ : |v.2-u.2| ≤ 1)
    {U : Set Site} (hu : u ∈ U) (hv : v ∈ U) (hw : (v.1,u.2) ∈ U) :
    Walk U u v := by
  let w : Site := (v.1,u.2)
  have he₁ : Walk U u w := by
    by_cases h : v.1 = u.1
    · have hwu : w=u := Prod.ext h rfl
      rw [hwu]
      exact Walk.refl hu
    · have hh : |v.1-u.1| = 1 := by
        have hp := abs_pos.mpr (sub_ne_zero.mpr h)
        omega
      exact (Walk.refl hu).tail (Or.inl ⟨hh,rfl⟩) hw
  by_cases h : v.2 = u.2
  · have hvw : v=w := Prod.ext rfl h
    simpa only [← hvw] using he₁
  · have hh : |v.2-u.2| = 1 := by
      have hp := abs_pos.mpr (sub_ne_zero.mpr h)
      omega
    exact he₁.tail (Or.inr (Or.inl ⟨rfl,hh⟩)) hv

/-- All vertices of the walk can be kept within a fixed tube about the
straight segment, including the end sites. -/
theorem segmentWalk (z : Site) :
    Walk {w : Site | ∃ t ∈ Icc (0:ℝ) 1, ‖equilateral w-t • equilateral z‖ ≤ 3} 0 z := by
  let U := {w : Site | ∃ t ∈ Icc (0:ℝ) 1, ‖equilateral w-t • equilateral z‖ ≤ 3}
  let N := siteRadius z+1
  let t (j : ℕ) : ℝ := (j:ℝ)/(N:ℝ)
  let a (j : ℕ) := roundedSite z (t j)
  have hN : 0 < (N:ℝ) := by dsimp [N]; positivity
  have htc (j : ℕ) (hj : j ≤ N) : t j ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold t; positivity,(div_le_one hN).2 (by exact_mod_cast hj)⟩
  have ha (j : ℕ) (hj : j ≤ N) : a j ∈ U :=
    ⟨t j,htc j hj,(roundedSite_error z _).trans (by norm_num)⟩
  have hstep (j : ℕ) (x : ℤ) (hx : x.natAbs ≤ siteRadius z) :
      |⌊t (j+1)*(x:ℝ)⌋-⌊t j*(x:ℝ)⌋| ≤ 1 := by
    apply abs_floor_sub_floor
    have he : t (j+1)*(x:ℝ)-t j*(x:ℝ) = (x:ℝ)/(N:ℝ) := by unfold t; push_cast; ring
    rw [he,abs_div,abs_of_pos hN,div_le_one hN]
    have hh : |(x:ℝ)| ≤ (siteRadius z:ℝ) := by
      have hh' : (x.natAbs:ℤ) ≤ (siteRadius z:ℤ) := by exact_mod_cast hx
      rw [Int.natCast_natAbs] at hh'
      exact_mod_cast hh' 
    dsimp [N]
    push_cast
    linarith
  have hop (j : ℕ) (hj : j+1 ≤ N) : Walk U (a j) (a (j+1)) := by
    have hc₁ : |(a (j+1)).1-(a j).1| ≤ 1 := hstep j z.1 (le_max_left _ _)
    have hc₂ : |(a (j+1)).2-(a j).2| ≤ 1 := hstep j z.2 (le_max_right _ _)
    apply axis_hop hc₁ hc₂ (ha j (by omega)) (ha (j+1) hj)
    let w : Site := ((a (j+1)).1,(a j).2)
    have hh : ‖equilateral w - equilateral (a j)‖ ≤ 1 := by
      rw [← one_smul ℝ (equilateral (a j))]
      apply (norm_equilateral_sub_smul_le _ _ _).trans
      simp only [one_mul,w,sub_self,abs_zero,add_zero]
      exact_mod_cast hc₁
    refine ⟨t j,htc j (by omega),?_⟩
    calc
      _ = ‖(equilateral w-equilateral (a j)) + (equilateral (a j)-t j • equilateral z)‖ := by
        congr 1
        abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ 3 := by linarith [roundedSite_error z (t j)]
  have hw (j : ℕ) (hj : j ≤ N) : Walk U (a 0) (a j) := by
    induction j with
    | zero => exact Walk.refl (ha 0 hj)
    | succ j ih => exact (ih (by omega)).trans (hop j hj)
  have h0 : a 0 = 0 := by unfold a t; push_cast; rw [zero_div,roundedSite_zero]
  have hZ : a N = z := by unfold a t; rw [div_self hN.ne',roundedSite_one]
  simpa only [h0,hZ] using hw N le_rfl

end
end KiwiLean.R398
