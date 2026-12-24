import KiwiLean.R411.MiddleProduct

/-! # Comparison of the two cubic exponents with the decay in §6.1 -/

noncomputable section
namespace KiwiLean.R411.Middle
open Real

variable {n k r : ℕ}

def H (n k : ℕ) := (k:ℝ)*(1-((k:ℝ)/n)^2)

theorem H_reverse (hn : 0 < n) (hr : r ≤ n) :
    H n (n-r) = (r:ℝ)*(2-3*((r:ℝ)/n)+((r:ℝ)/n)^2) := by
  unfold H
  rw [Nat.cast_sub hr]
  field_simp
  ring

theorem H_lower (hn : 0 < n) (hk : k ≤ n) : 0.75 * (min k (n-k):ℕ) ≤ H n k := by
  rcases le_total k (n-k) with h|h
  · rw [min_eq_left h,H]
    have ha := ratio_half hn (show 2*k ≤ n by omega)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [show 0 ≤ (k:ℝ)/n by positivity]) (by positivity)
  · rw [min_eq_right h]
    have he := H_reverse hn (show n-k ≤ n by omega)
    rw [Nat.sub_sub_self hk] at he
    rw [he,mul_comm]
    have ha := ratio_half hn (show 2*(n-k) ≤ n by omega)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [sq_nonneg (((n-k:ℕ):ℝ)/n-1/2)]

theorem forward_exp (hn : 0 < n) (hk : 2*k ≤ n) :
    0.98 * Real.exp (-0.073*H n k) ≤ Real.exp (-0.066*k) * Real.exp (fwd n k) := by
  have ha := ratio_half hn hk
  have hh : ((k:ℝ)/n)^2 ≤ 1/4 := by nlinarith [show 0 ≤ (k:ℝ)/n by positivity]
  refine le_trans (mul_le_mul_of_nonneg_right
    (show 0.98 ≤ Real.exp (-0.02) by linarith [Real.add_one_le_exp (-0.02)]) (by positivity)) ?_
  rw [← Real.exp_add,← Real.exp_add, Real.exp_le_exp,H,fwd]
  linarith only [hh,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) k),
    Nat.cast_nonneg (α := ℝ) k]

theorem backward_exp (hn : 0 < n) (hr : 2*r ≤ n) :
    0.88 * Real.exp (-0.073*H n (n-r)) ≤ Real.exp (-0.145*r) * Real.exp (rev n r) := by
  have ha := ratio_half hn hr
  have hh : 0 ≤ (r:ℝ)/n := by positivity
  have hi := mul_le_mul_of_nonneg_right ha (mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hh)
  refine le_trans (mul_le_mul_of_nonneg_right
    (show 0.88 ≤ Real.exp (-0.12) by linarith [Real.add_one_le_exp (-0.12)]) (by positivity)) ?_
  rw [← Real.exp_add,← Real.exp_add, Real.exp_le_exp,H_reverse hn (by omega),rev]
  linarith only [ha,hi,Nat.cast_nonneg (α := ℝ) r,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hh]

#print axioms H_lower
#print axioms forward_exp
#print axioms backward_exp

end KiwiLean.R411.Middle
