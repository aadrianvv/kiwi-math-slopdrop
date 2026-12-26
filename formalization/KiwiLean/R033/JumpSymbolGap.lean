import KiwiLean.R033.JumpSymbolDecay

/-! Lift small frequencies by an integer multiple until the summation-by-parts estimate applies. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem cosine_defect_mul (n : ℕ) (x : ℝ) :
    1 - cos (n*x) ≤ (n:ℝ)^2 * (1 - cos x) := by
  have bound (m : ℕ) (y : ℝ) : |sin (m*y)| ≤ m * |sin y| := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,sin_add,add_mul,one_mul]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih)
        (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
  have sq := pow_le_pow_left₀ (abs_nonneg _) (bound n (x/2)) 2
  rw [mul_pow,sq_abs,sq_abs] at sq
  have defect (y : ℝ) : 1 - cos y = 2 * sin (y/2)^2 := by
    have H := cos_two_mul_eq_one_sub (y/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at H
    linarith
  rw [defect,defect,mul_div_assoc]
  linarith

theorem jumpSymbol_defect_mul {h : ℝ} (hp : 0 < h) (s : ℝ) (n : ℕ) :
    1 - jumpSymbol h (n*s) ≤ (n:ℝ)^2 * (1 - jumpSymbol h s) := by
  have H (t : ℝ) := (jumpWeight_sum hp).sub (jumpSymbol_summable hp t).hasSum
  refine hasSum_le (fun i => ?_) (H (n*s)) ((H s).mul_left ((n:ℝ)^2))
  rw [show (i:ℝ)*h*(n*s) = n*((i:ℝ)*h*s) by ring]
  linarith only [mul_le_mul_of_nonneg_left (cosine_defect_mul n ((i:ℝ)*h*s))
    (jumpWeight_pos hp i.natAbs).le]

theorem jumpSymbol_gap {h s : ℝ} (hp : 0 < h) (h1 : h ≤ 1) (sp : 0 < s) (s1 : s ≤ 1) :
    s^2 / 8 ≤ 1 - jumpSymbol h s := by
  let n := ⌈1/s⌉₊
  have lo : 1 ≤ n*s := (div_le_iff₀ sp).mp (Nat.le_ceil _)
  have hi : n*s ≤ 2 := by
    have d : (n:ℝ) < 1/s+1 := Nat.ceil_lt_add_one (by positivity)
    have H := mul_lt_mul_of_pos_right d sp
    rw [add_mul,div_mul_cancel₀ _ sp.ne',one_mul] at H
    linarith
  have band : h*(n*s) ≤ π := (mul_le_of_le_one_left (by positivity) h1).trans
    (hi.trans (by linarith [Real.pi_gt_three]))
  have mid := jumpSymbol_decay hp (zero_lt_one.trans_le lo) band
  have low : 1 / 2 ≤ 1 - jumpSymbol h (n*s) := by
    have x : 1/(2*((n:ℝ)*s)) ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith [(le_abs_self _).trans (mid.trans x)]
  have nn : 0 < (n:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le lo) sp.le
  apply (mul_le_mul_iff_right₀ (pow_pos nn 2)).mp
  have hl := low.trans (jumpSymbol_defect_mul hp s n)
  nlinarith [sq_nonneg ((n:ℝ)*s-2),mul_self_le_mul_self (by positivity) hi]

#print axioms jumpSymbol_gap
end KiwiLean.R033
