import KiwiLean.R411.CapWitness

/-! # Comparison with the polynomial witnesses below the Chebyshev cap -/
namespace KiwiLean.R411
open Central Real Middle
open Spline (D)

variable {n k : ℕ} {τ : ℝ}

theorem near_cap_cost (hn : 100 ≤ n) (hk : 38 ≤ k) (hr : 4 ≤ n-k) (τ : ℝ) :
    2/(2*(k:ℝ)+1) + capRatio n k τ/(((n-k:ℕ):ℝ)*beta n k) ≤ capRatio n k τ := by
  have hn' : 0 < n := by omega
  have hk' : (38:ℝ) ≤ k := by exact_mod_cast hk
  have hr' : (4:ℝ) ≤ ((n-k:ℕ):ℝ) := by exact_mod_cast hr
  have hv := capRatio_pos hn (by omega : k < n) τ
  have hb : 2.8 ≤ ((n-k:ℕ):ℝ)*beta n k := by nlinarith [beta_min (by omega) hr]
  have h1 : capRatio n k τ/(((n-k:ℕ):ℝ)*beta n k) ≤ 0.4*capRatio n k τ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : 2/(2*(k:ℝ)+1) ≤ 0.6*capRatio n k τ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((prev_floor hn (by omega : k < n)).trans (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 0.6))
    have he : (n:ℝ) = ((n-k:ℕ):ℝ) + k := by rw [Nat.cast_sub (by omega : k ≤ n)]; ring
    field_simp
    nlinarith
  linarith only [h1,h2]

theorem central_cap_long (hk : 38 ≤ k) (hr : 4 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k))
    (hl : (0.1:ℝ)*n ≤ ((n-k:ℕ):ℝ)) :
    bound n k ≤ D (n-1) k / D n k := by
  have hn : 100 ≤ n := by omega
  have hkn : k < n := by omega
  have hn' : 0 < n := by omega
  have hf : 0.049 ≤ D (n-1) k / D n k := by
    refine le_trans ?_ (prev_floor hn hkn)
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ hf
  by_cases h : k ≤ 49
  · have hh := small (by omega : 256 ≤ n) hk h
    have he : 12 < Real.exp (0.077*k) := by
      refine lt_of_lt_of_le ?_ (Real.exp_le_exp.mpr
        (show (2.9:ℝ) ≤ 0.077*k by linarith [show 38 ≤ (k:ℝ) by exact_mod_cast hk]))
      refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
      norm_num [Finset.sum_range_succ,Nat.factorial]
    rw [neg_mul,Real.exp_neg,←div_eq_mul_inv] at hh
    exact hh.le.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  by_cases h' : n-k ≤ 49
  · have hl' : 26 ≤ n-k := by
      have hh : (256:ℝ) ≤ n := by exact_mod_cast (show 256 ≤ n by omega)
      have : (25:ℝ) < ((n-k:ℕ):ℝ) := by linarith
      exact_mod_cast this
    refine (large_rational (by omega) hl' h').le.trans ?_
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.854) (by norm_num) hl')
      (by norm_num : (0:ℝ) ≤ 0.4)) (by norm_num)
  refine (middle (by omega : 50 ≤ k) (by omega : 50 ≤ n-k)).le.trans ?_
  have hmin : (50:ℝ) ≤ ((min k (n-k):ℕ):ℝ) := by
    exact_mod_cast (show 50 ≤ min k (n-k) by omega)
  have hs : 7 ≤ √((min k (n-k):ℕ):ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans ?_
  · linarith [H_lower hn' hkn.le]
  rw [div_le_iff₀ (by linarith)]
  linarith

#print axioms near_cap_cost
#print axioms central_cap_long
end KiwiLean.R411
