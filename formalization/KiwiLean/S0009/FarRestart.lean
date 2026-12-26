import KiwiLean.S0009.TrialKernel
import KiwiLean.S0009.Witness

/-! At a sufficiently long separation the earlier walk lies below the
new witness. Deleting it costs at most one inverse level in the later
normalized threshold. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

lemma shift_half {x : ℝ} (p : 2 ≤ x) : x/2 ≤ x-1/x := by
  have xp : 0 < x := by linarith
  field_simp
  nlinarith

lemma price_shift {x : ℝ} (p : 2 ≤ x) :
    price (x-1/x) ≤ (8*exp 1)*price x := by
  have xp : 0 < x := by linarith
  have u := shift_half p
  have q : 0 < x-1/x := (half_pos xp).trans_le u
  have E : -((x-1/x)^2)/2 ≤ 1 + -(x^2)/2 := by
    field_simp
    nlinarith
  unfold price
  calc
    _ ≤ exp (1 + -(x^2)/2)/(x/2)^3 := by gcongr
    _ = _ := by rw [exp_add];field_simp;ring

lemma far_margin {m n : ℕ} {x y : ℝ} (yp : 2 ≤ y) (q : x ≤ y)
    (h : 16*m*y^4 < (n:ℝ)) :
    2*x*√m + (y-1/y)*√(n-m) ≤ y*√n := by
  have k : 0 < y := by linarith
  have u : 0 ≤ y-1/y := by linarith [shift_half yp]
  have C : 2*y^2*√m ≤ √n := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ) by positivity) (show 0 ≤ y^4 by positivity)]
  have R : 2*x*√m ≤ 1/y*√n := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ k]
    linarith [mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ y*√m)]
  have S := mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (show (n:ℝ)-m ≤ n by linarith [(show 0 ≤ (m:ℝ) by positivity)])) u
  linarith

lemma far_restart {m n : ℕ} (p : m < n) {x y : ℝ} (yp : 2 ≤ y) (q : x ≤ y)
    (h : 16*m*y^4 < (n:ℝ)) :
    Witness m x ∩ Witness n y ⊆
      Witness m x ∩ {w | shift w m ∈ MaxHit (n-m) ((y-1/y)*√((n-m:ℕ):ℝ))} := by
  rintro w ⟨u,v⟩
  have F := far_margin yp q h
  have B : 0 ≤ (y-1/y)*√((n:ℝ)-m) :=
    mul_nonneg (by linarith [shift_half yp]) (sqrt_nonneg _)
  have yt : 0 < y := by linarith
  have R : 0 ≤ √n/y := by positivity
  have G (i : ℕ) (l : i ≤ m) : (position w i:ℝ) ≤ 2*x*√m := u.2.2.2 i l
  refine ⟨u, (v.1.restart p.le (fun i hi => by linarith [G _ hi.le])).hit ?_⟩
  rw [Nat.cast_sub p.le]
  linarith [G m le_rfl]

end KiwiLean.S0009
