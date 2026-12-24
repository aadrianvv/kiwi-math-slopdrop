import KiwiLean.R411.SmallReference

/-! # Upper estimate for the normalizing factorial

A single integer check starts the induction. The successive quotient
is bounded by the exponential of a lower estimate for its logarithm.
-/
namespace KiwiLean.R411
open Real Spline

variable {n : ℕ}

private theorem sigma_growth (hn : 256 ≤ n) :
    2 * (n:ℝ)^n ≤ 0.745 * ((n:ℝ)+1)^n := by
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl : 0.996 ≤ (n:ℝ) * Real.log (((n:ℝ)+1)/n) := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at hh ⊢
    have hx : 0.996 ≤ (n:ℝ)/(n+1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have he : (n:ℝ) / (n+1) = n * (1 - (n:ℝ)/(n+1)) := by field_simp; ring
    exact hx.trans (he.le.trans (mul_le_mul_of_nonneg_left (by linarith) hn0.le))
  have he : (2:ℝ) / 0.745 ≤ Real.exp 0.996 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hu := he.trans (Real.exp_le_exp.mpr hl)
  rw [Real.exp_nat_mul, Real.exp_log (by positivity), div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)] at hu
  exact hu.trans_eq (mul_comm _ _)

theorem sigma_upper (hn : 256 ≤ n) : sigma n ≤ (0.745 * (n:ℝ))^n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : (2:ℚ)^(256-1:ℕ) * (Nat.factorial 256 : ℚ) ≤ (0.745 * (256:ℚ))^256 := by
      decide +kernel
    have he := (Rat.cast_le (K := ℝ)).mpr h
    unfold sigma
    push_cast at he ⊢
    exact he
  | succ n hn ih =>
    have hs : sigma (n+1) = sigma n * (2*(n+1:ℝ)) := by
      unfold sigma
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        show (2:ℝ)^n = 2^(n-1)*2 by rw [←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]]
      ring
    rw [hs, Nat.cast_add, Nat.cast_one]
    refine le_trans (mul_le_mul_of_nonneg_right ih (by positivity)) ?_
    rw [pow_succ, mul_pow, mul_pow]
    linear_combination (0.745^n * ((n:ℝ)+1)) * sigma_growth hn

theorem D_self_sigma (hn : 0 < n) : D n n = sigma n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold D sigma
  rw [← two_mul n, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
    show (2:ℝ)^n = 2^(n-1)*2 by rw [←pow_succ, Nat.sub_add_cancel hn]]
  field_simp
  norm_num

#print axioms sigma_upper
#print axioms D_self_sigma
end KiwiLean.R411
