import KiwiLean.R411.LargeReference
import KiwiLean.R411.FirstTestTheorem

/-! # The uniform lower bound in §6.3

For the complementary orders we use the first test with a rational
lower factor 2/5, and the reflected recurrence for the reference jet.
-/

namespace KiwiLean.R411
open Real Spline

variable {n k r : ℕ}

theorem rationalFactor_large (hk : 207 ≤ k) (hr : 4 ≤ r) :
    (0.4:ℝ) ≤ (rationalFactor k r : ℝ) := by
  have hk' : (207:ℝ) ≤ k := by exact_mod_cast hk
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  unfold rationalFactor
  push_cast
  refine le_trans (b := (36/25:ℝ) * (1/(1+(1+1/207)*(1+1/4)/2)-1/3)) (by norm_num) ?_
  gcongr

theorem large_scale_exponential (hr : r ≤ 49) :
    0.35 * Real.exp (-0.156 * r) < 0.4 * 0.854^r := by
  have he : Real.exp (-0.156) ≤ 0.856 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.156) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  rw [mul_comm (-0.156:ℝ), Real.exp_nat_mul]
  refine lt_of_le_of_lt (b := 0.35 * (0.856:ℝ)^r) (by gcongr) ?_
  have h : (0.856/0.854:ℝ)^r ≤ (0.856/0.854:ℝ)^49 := by gcongr; norm_num
  have ht : (0.856/0.854:ℝ)^49 < 0.4/0.35 := by norm_num
  have hu := h.trans_lt ht
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity), mul_comm _ (0.35:ℝ)] at hu
  exact hu

theorem large_orders_rational (hn : 256 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 49) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ 0.4 * 0.854^(n-k) ≤
      |iteratedDeriv k f 0| /
        iteratedDeriv k (fun x => (Polynomial.Chebyshev.T ℝ n).eval x) 1 := by
  obtain ⟨f,hf,he⟩ := first_test_rational (n := n) (k := k) (by omega) (by omega)
  rw [chebyshev_endpoint (by omega) (by omega)]
  refine ⟨f,hf,le_trans ?_ he⟩
  rw [mul_comm]
  exact mul_le_mul (large_reference_lower hn (by omega) hu)
    (rationalFactor_large (by omega) hl) (by norm_num) (reference_pos (by omega) (by omega)).le

/-- The exponential comparison for small complementary orders. -/
theorem large_orders_exponential (hn : 256 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 49) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ 0.35 * Real.exp (-0.156 * ((n-k:ℕ):ℝ)) <
      |iteratedDeriv k f 0| /
        iteratedDeriv k (fun x => (Polynomial.Chebyshev.T ℝ n).eval x) 1 := by
  obtain ⟨f,hf,he⟩ := large_orders_rational hn hl hu
  exact ⟨f,hf,(large_scale_exponential hu).trans_le he⟩

theorem large_scale_central (hn : 256 ≤ n) (hu : n-k ≤ 25) :
    3 / ((2*k+1:ℕ):ℝ) < 0.4 * 0.854^(n-k) := by
  have hc : (415:ℝ) ≤ ((2*k+1:ℕ):ℝ) := by exact_mod_cast (show 415 ≤ 2*k+1 by omega)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hc)
    (lt_of_lt_of_le (b := 0.4 * (0.854:ℝ)^25) (by norm_num)
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hu)
        (by norm_num)))

/-- The central estimate in (6) suffices up to complementary order 25. -/
theorem large_orders_central (hn : 256 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 25) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ 3 / ((2*k+1:ℕ):ℝ) <
      |iteratedDeriv k f 0| /
        iteratedDeriv k (fun x => (Polynomial.Chebyshev.T ℝ n).eval x) 1 := by
  obtain ⟨f,hf,he⟩ := large_orders_rational hn hl (by omega : n-k ≤ 49)
  exact ⟨f,hf,(large_scale_central hn hu).trans_le he⟩

#print axioms large_orders_exponential
#print axioms large_orders_central

end KiwiLean.R411
