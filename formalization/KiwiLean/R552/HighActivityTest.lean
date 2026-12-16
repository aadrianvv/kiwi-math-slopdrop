import KiwiLean.R552.LocalTestSolution
import KiwiLean.R552.Occupancy

/-! # High-activity row estimates of QUADRATIC (5)

Both systems have nonnegative solutions and nonpositive off-diagonal
entries. The diagonal bounds give explicit estimates without using
the mesoscopic comparison barrier.
-/

set_option autoImplicit false

open Set Finset
noncomputable section
namespace KiwiLean.R552

private theorem slope_equation {D : ℕ} {x : ℝ} {h : ℕ → ℝ}
    (hs : ∀ i ≤ D, occupancyTestOp D x h i = 1) {i : ℕ} (hi : i < D) :
    occupancySlopeOp D x (fun j => h j - h (j+1)) i = 2*x*h (i+1) := by
  have he : occupancyTestOp D x h i - occupancyTestOp D x h (i+1) =
      occupancySlopeOp D x (fun j => h j - h (j+1)) i - 2*x*h (i+1) := by
    cases i with
    | zero => simp [occupancyTestOp,occupancySlopeOp]; ring
    | succ i =>
      simp only [occupancyTestOp,occupancySlopeOp,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
      ring
  rw [hs _ hi.le,hs _ (Nat.succ_le_of_lt hi),sub_self] at he
  linarith

private theorem testOp_from_boundary {D : ℕ} {x : ℝ} {h : ℕ → ℝ}
    (he : ∀ r ≤ D+1, leftTest (D+1) h r - x*rightTest h r = ((D+1:ℕ):ℝ)*h 0-r) :
    ∀ i ≤ D, occupancyTestOp D x h i = 1 := by
  intro i hi
  have HH := he i (by omega)
  have HN := he (i+1) (by omega)
  have H : occupancyTestOp D x h i =
      (leftTest (D+1) h i - x*rightTest h i) - (leftTest (D+1) h (i+1) - x*rightTest h (i+1)) := by
    cases i with
    | zero => simp [leftTest,rightTest,occupancyTestOp]; ring
    | succ i =>
      simp only [leftTest,rightTest,occupancyTestOp,Nat.add_sub_cancel,Nat.cast_succ]
      ring
  rw [H,HH,HN]
  push_cast
  ring

private theorem back_nonneg {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    0 ≤ x*i*((i:ℝ)-1) := by
  by_cases h : i = 0
  · simp [h]
  · have H : (1:ℝ) ≤ i := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
    positivity

private theorem high_row_height {D : ℕ} {x : ℝ} (hx : 0 ≤ x) (hxU : x ≤ 2*((D:ℝ)+1))
    {h : ℕ → ℝ} (hp : ∀ i ≤ D, 0 ≤ h i)
    (he : ∀ i ≤ D, occupancyTestOp D x h i = 1) {i : ℕ} (hi : i ≤ D) :
    1/(2*((D:ℝ)+1)*((i:ℝ)+1)^2) ≤ h i := by
  let d : ℝ := (D:ℝ)+1
  have hd : 0 < d := by dsimp [d]; positivity
  have hiR : (i:ℝ) ≤ D := by exact_mod_cast hi
  have hprev : 0 ≤ x*i*((i:ℝ)-1)*h (i-1) :=
    mul_nonneg (back_nonneg hx i) (hp _ (by omega))
  have hnext : 0 ≤ ((D:ℝ)-i)*h (i+1) := by
    by_cases hD : i = D
    · simp [hD]
    · exact mul_nonneg (sub_nonneg.mpr hiR) (hp _ (by omega))
  have H := he i hi
  unfold occupancyTestOp at H
  have h1 : 1 ≤ (d-i+x*i*((i:ℝ)+1))*h i := by
    dsimp [d]
    linarith only [H,hprev,hnext]
  have hI0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have hI := mul_le_mul_of_nonneg_right hxU (show 0 ≤ (i:ℝ)*((i:ℝ)+1) by positivity)
  have hD' : d-i+x*i*((i:ℝ)+1) ≤ 2*d*((i:ℝ)+1)^2 := by
    nlinarith only [hI,hd,hI0,mul_nonneg hd.le hI0]
  exact (div_le_iff₀ (by positivity)).mpr
    (h1.trans ((mul_le_mul_of_nonneg_right hD' (hp i hi)).trans_eq (mul_comm _ _)))

private theorem high_row_slope {D : ℕ} {x U : ℝ} (hx : 0 ≤ x) (hU : 0 < U)
    (hxL : ((D:ℝ)+1)/U ≤ x) (hxU : x ≤ 2*((D:ℝ)+1))
    {h : ℕ → ℝ} (hh : Antitone h) (hp : ∀ i ≤ D, 0 ≤ h i)
    (he : ∀ i ≤ D, occupancyTestOp D x h i = 1) {i : ℕ} (hi : i < D) :
    1/(2*U*((D:ℝ)+1)*((i:ℝ)+2)^4) ≤ h i-h (i+1) := by
  let d : ℝ := (D:ℝ)+1
  let z : ℝ := (i:ℝ)+2
  let g (j : ℕ) := h j-h (j+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hg (j : ℕ) : 0 ≤ g j := sub_nonneg.mpr (hh (Nat.le_succ j))
  have hiR : (i:ℝ)+1 ≤ D := by exact_mod_cast Nat.succ_le_of_lt hi
  have hprev : 0 ≤ x*i*((i:ℝ)-1)*g (i-1) :=
    mul_nonneg (back_nonneg hx i) (hg _)
  have hnext : 0 ≤ ((D:ℝ)-i-1)*g (i+1) :=
    mul_nonneg (by linarith only [hiR]) (hg _)
  have H : occupancySlopeOp D x g i = 2*x*h (i+1) := slope_equation he hi
  unfold occupancySlopeOp at H
  have h1 : 2*x*h (i+1) ≤ (d-i+x*i*((i:ℝ)+3))*g i := by
    dsimp [d]
    linarith only [H,hprev,hnext]
  have hI0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have hI := mul_le_mul_of_nonneg_right hxU (show 0 ≤ (i:ℝ)*((i:ℝ)+3) by positivity)
  have hD' : d-i+x*i*((i:ℝ)+3) ≤ 2*d*z^2 := by
    dsimp [z]
    nlinarith only [hI,hd,hI0,mul_nonneg hd.le hI0]
  have hH : 1/(2*d*z^2) ≤ h (i+1) := by
    simpa only [Nat.cast_succ,d,z,add_assoc,one_add_one_eq_two] using
      high_row_height hx hxU hp he (Nat.succ_le_of_lt hi)
  have HL : x/(d*z^2) ≤ (2*d*z^2)*g i := calc
    _ = (2*x)*(1/(2*d*z^2)) := by field_simp [hd.ne',hz.ne']
    _ ≤ 2*x*h (i+1) := mul_le_mul_of_nonneg_left hH (by positivity)
    _ ≤ _ := h1.trans (mul_le_mul_of_nonneg_right hD' (hg i))
  have HT : x/(2*d^2*z^4) ≤ g i := (div_le_iff₀ (by positivity)).mpr (calc
    _ = (x/(d*z^2))*(d*z^2) := by field_simp [hd.ne',hz.ne']
    _ ≤ ((2*d*z^2)*g i)*(d*z^2) := mul_le_mul_of_nonneg_right HL (by positivity)
    _ = _ := by ring)
  change 1/(2*U*d*z^4) ≤ g i
  calc
    _ = (d/U)/(2*d^2*z^4) := by field_simp [hU.ne',hd.ne',hz.ne']
    _ ≤ _ := (div_le_div_of_nonneg_right hxL (by positivity)).trans HT

theorem exists_highActivityTest (D : ℕ) {x U : ℝ} (hU : 0 < U) (hx : 0 < x)
    (hxL : ((D:ℝ)+1)/U ≤ x) (hxU : x ≤ 2*((D:ℝ)+1)) :
    ∃ h : ℕ → ℝ, Antitone h ∧
      (∀ i ≤ D, 1/(2*((D:ℝ)+1)*((i:ℝ)+1)^2) ≤ h i) ∧
      (∀ i < D, 1/(2*U*((D:ℝ)+1)*((i:ℝ)+2)^4) ≤ h i-h (i+1)) ∧
      ∀ r ≤ D+1, leftTest (D+1) h r - x*rightTest h r = ((D+1:ℕ):ℝ)*h 0-r := by
  obtain ⟨h,hh,hp,_,he⟩ := exists_occupancyTest D hx
  have hB (r : ℕ) (hr : r ≤ D+1) : leftTest (D+1) h r - x*rightTest h r =
      ((D+1:ℕ):ℝ)*h 0-r := by
    unfold leftTest rightTest
    convert he r hr using 1
    ring
  have hsys := testOp_from_boundary hB
  have hp0 (i : ℕ) (hi : i ≤ D) : 0 ≤ h i := (hp i hi).le
  exact ⟨h,hh,fun i hi => high_row_height hx.le hxU hp0 hsys hi,
    fun i hi => high_row_slope hx.le hU hxL hxU hh hp0 hsys hi,hB⟩

#print axioms exists_highActivityTest

end KiwiLean.R552
