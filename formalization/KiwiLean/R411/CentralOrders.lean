import KiwiLean.R411.CentralGrid
import KiwiLean.R411.SmallOrders

/-! # Comparisons of the central envelope with the endpoint tests

The explicit bound (11) suffices for all middle orders and for the parts
of the outer ranges where the elementary central estimate is too large.
-/

namespace KiwiLean.R411.Central
open Real Middle Spline

variable {n k : ℕ}

theorem middle (hk : 50 ≤ k) (hr : 50 ≤ n-k) :
    bound n k < 0.20 / √((min k (n-k) : ℕ):ℝ) * Real.exp (-0.073*H n k) := by
  have hm : 50 ≤ min k (n-k) := by omega
  have hm' : (50:ℝ) ≤ ((min k (n-k) : ℕ):ℝ) := by exact_mod_cast hm
  have hh : 36 ≤ H n k := by
    linarith [H_lower (show 0 < n by omega) (show k ≤ n by omega)]
  have he : 80 < Real.exp (4.5:ℝ) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 12)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hc : 16 * Real.exp (1-0.23*H n k) < 0.20 * Real.exp (-0.073*H n k) := by
    have hu := he.trans_le (Real.exp_le_exp.mpr
      (show 4.5 ≤ -0.073*H n k - (1-0.23*H n k) by linarith))
    rw [Real.exp_sub,lt_div_iff₀ (by positivity)] at hu
    linarith
  refine lt_of_le_of_lt (bound_upper (by omega) (by omega) hh) ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact lt_of_lt_of_le (div_lt_div_of_pos_right hc
    (by have : 0 < k := (by omega); positivity))
    (div_le_div_of_nonneg_left (by positivity) (by have : 0 < min k (n-k) := (by omega); positivity)
      (Real.sqrt_le_sqrt (by exact_mod_cast min_le_left k (n-k))))

private theorem outer {x : ℝ} (hk : 38 ≤ k) (hr : 26 ≤ n-k) (hp : 36 ≤ H n k)
    (hx : x + 4 ≤ 0.23*H n k) :
    bound n k < 0.35 * Real.exp (-x) := by
  have he : 9 < Real.exp (3:ℝ) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hu := he.trans_le (Real.exp_le_exp.mpr
    (show 3 ≤ -x-(1-0.23*H n k) by linarith))
  rw [Real.exp_sub,lt_div_iff₀ (by positivity)] at hu
  have hh : 6 ≤ √(k:ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith [show (38:ℝ) ≤ k by exact_mod_cast hk])
  refine lt_of_le_of_lt (bound_upper hk hr hp)
    (lt_of_le_of_lt (b := 3 * Real.exp (1-0.23*H n k)) ?_ ?_)
  · exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by linarith)) (by positivity)
  · linarith [Real.exp_pos (1-0.23*H n k)]

theorem small (hn : 256 ≤ n) (hl : 38 ≤ k) (hu : k ≤ 49) :
    bound n k < 0.543 * Real.exp (-0.077*k) := by
  have hk : (38:ℝ) ≤ k := by exact_mod_cast hl
  have hh : 0.96*k ≤ H n k := by
    have ha : (k:ℝ)/n ≤ 0.2 := by
      have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ (by linarith)]
      linarith [show (k:ℝ) ≤ 49 by exact_mod_cast hu]
    rw [H,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [show 0 ≤ (k:ℝ)/n by positivity]) (by positivity)
  rw [neg_mul]
  exact (outer hl (by omega) (by linarith : 36 ≤ H n k)
    (by linarith : 0.077*k + 4 ≤ 0.23*H n k)).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem large (hn : 256 ≤ n) (hl : 26 ≤ n-k) (hu : n-k ≤ 49) :
    bound n k < 0.35 * Real.exp (-0.156*((n-k:ℕ):ℝ)) := by
  have hr : (26:ℝ) ≤ ((n-k:ℕ):ℝ) := by exact_mod_cast hl
  have hh : 1.4*((n-k:ℕ):ℝ) ≤ H n k := by
    have ha : ((n-k:ℕ):ℝ)/n ≤ 0.2 := by
      have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ (by linarith)]
      linarith [show ((n-k:ℕ):ℝ) ≤ 49 by exact_mod_cast hu]
    have he := H_reverse (show 0 < n by omega) (show n-k ≤ n by omega)
    rw [Nat.sub_sub_self (show k ≤ n by omega)] at he
    rw [he,mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  rw [neg_mul]
  exact outer (by omega) hl (by linarith : 36 ≤ H n k) (by linarith)

theorem middle_strong (hk : 50 ≤ k) (hr : 50 ≤ n-k) :
    bound n k < 0.22 / √((min k (n-k) : ℕ):ℝ) * Real.exp (-0.073*H n k) := by
  refine (middle hk hr).trans_le ?_
  gcongr
  norm_num

theorem large_rational (hn : 256 ≤ n) (hl : 26 ≤ n-k) (hu : n-k ≤ 49) :
    bound n k < 0.4 * 0.854^(n-k) :=
  (large hn hl hu).trans (large_scale_exponential hu)

theorem large_coarse (hn : 256 ≤ n) (_hl : 4 ≤ n-k) (hu : n-k ≤ 25) :
    3 / ((2*k+1:ℕ):ℝ) < 0.4 * 0.854^(n-k) := large_scale_central hn hu

#print axioms middle_strong
#print axioms small
#print axioms large_rational
#print axioms large_coarse
end KiwiLean.R411.Central
