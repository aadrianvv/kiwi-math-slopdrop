import KiwiLean.R411.FrozenComparison

/-! # The product in the collar gain criterion

Pairing the rising factorial from its ends bounds its geometric mean.
The odd factors in the denominator admit a uniform Stirling estimate.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Real Spline

variable {n k : ℕ}

theorem ascending (n k : ℕ) :
    (n.ascFactorial k:ℝ) ≤ ((n:ℝ)+k/2)^k := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero => simp
  | one => simp [Nat.ascFactorial_succ]
  | more k ih _ =>
    rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ,←Nat.succ_ascFactorial]
    push_cast
    rw [show (n:ℝ)+(k+2)/2 = (n+1:ℝ)+k/2 by ring,pow_add]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ih (n+1)) (by positivity)) (by positivity)) ?_
    push_cast
    rw [←mul_assoc,mul_comm ((_:ℝ)^k)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((k:ℝ)+2)]) (by positivity)

theorem odd_factors (hk : 0 < k) :
    (4*(k:ℝ)/Real.exp 1)^k * k.factorial ≤ (2*k).factorial := by
  have hh : Stirling.stirlingSeq k ≤ 2 := by
    have hu := Stirling.stirlingSeq'_antitone (show 0 ≤ k-1 by omega)
    simp only [Function.comp_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel hk,
      Nat.zero_add,Stirling.stirlingSeq_one] at hu
    refine hu.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_one_lt_d9, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_nonneg (2:ℝ)]
  rw [Stirling.stirlingSeq,div_le_iff₀ (by positivity)] at hh
  have hl := Stirling.le_factorial_stirling (2*k)
  push_cast at hl
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (4*(k:ℝ)/Real.exp 1)^k)).trans
    (le_trans ?_ hl)
  have he : 2*√(2*(k:ℝ)) ≤ √(2*π*(2*k:ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [Real.pi_gt_three]
  rw [show 2*k = k*2 from Nat.mul_comm _ _,pow_mul,
    show ((2*(k:ℝ)/Real.exp 1)^k) ^ 2 = (4*(k:ℝ)/Real.exp 1)^k * ((k:ℝ)/Real.exp 1)^k by
      rw [←mul_pow,←pow_mul,Nat.mul_comm,pow_mul]
      congr 1
      ring]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (by positivity))
  ring

theorem ratio_product (hn : 0 < n) (k : ℕ) :
    ((n-k).factorial:ℝ) * D n k / n.factorial =
      (n.ascFactorial k:ℝ) * 2^k * k.factorial / (2*k).factorial := by
  have he : (n:ℝ) * (n+k).factorial =
      ((n:ℝ)+k) * n.factorial * (n.ascFactorial k:ℝ) := by
    exact_mod_cast (show n * (n+k).factorial =
      (n+k)*n.factorial*n.ascFactorial k by
        rw [← Nat.factorial_mul_ascFactorial,←mul_assoc,mul_comm n,mul_assoc,
          Nat.succ_ascFactorial]
        ring)
  unfold D
  field_simp
  linear_combination he

def width (n k : ℕ) := 0.70*(k:ℝ)/(n+(k:ℝ)/2)

theorem product_bound (hn : 0 < n) (hk : 0 < k) :
    width n k ^ k * ((n-k).factorial:ℝ) * D n k / n.factorial ≤ (0.952:ℝ)^k := by
  have ht : 0 < width n k := by unfold width; positivity
  rw [mul_assoc, mul_div_assoc, ratio_product hn]
  have h₁ := ascending n k
  have h₂ := odd_factors hk
  apply le_trans (b := (0.35*Real.exp 1)^k) _ (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.exp_one_lt_d9]) _)
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  have he : width n k ^ k * (((n:ℝ)+k/2)^k * 2^k * k.factorial) =
      (0.35*Real.exp 1)^k * ((4*(k:ℝ)/Real.exp 1)^k * k.factorial) := by
    rw [←mul_assoc,←mul_assoc,←mul_assoc,←mul_pow,←mul_pow,←mul_pow]
    unfold width
    congr 2
    field_simp
    ring
  refine le_trans ?_ ((le_of_eq he).trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  gcongr

#print axioms product_bound
end KiwiLean.R411.Collar
