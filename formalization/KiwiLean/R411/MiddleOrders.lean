import KiwiLean.R411.MiddleExponent
import KiwiLean.R411.MiddleSigma
import KiwiLean.R411.FirstTestTheorem

/-! # The uniform endpoint lower bound in §6.1

The two directions of the product recurrence give a common estimate for
the reference jet. With the rational version of (17) this yields the
claimed lower bound, even with 0.22 in place of 0.20.
-/
namespace KiwiLean.R411
open Real Spline Middle

variable {n k r : ℕ}

namespace Middle

theorem forward_reference (hk : 0 < k) (hu : 2*k ≤ n) :
    0.49 * Real.exp (-0.073*H n k) ≤ reference n k * √(k:ℝ) := by
  have hn : 0 < n := by omega
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hb := binomRatio_pos k
  rw [reference,mul_div_right_comm]
  change _ ≤ weight n k * _ * _
  calc
    _ = 1/2 * (0.98 * Real.exp (-0.073*H n k)) := by ring
    _ ≤ binomRatio k * √(k:ℝ) * (Real.exp (-0.066*k)*Real.exp (fwd n k)) :=
      mul_le_mul (binomRatio_lower hk) (forward_exp hn hu) (by positivity) (by positivity)
    _ ≤ binomRatio k * √(k:ℝ) *
        ((4/(π*n))^k * sigma n ^ ((k:ℝ)/n) * Real.exp (fwd n k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (forward_sigma hn)
        (by positivity)) (by positivity)
    _ = (4/(π*n))^k * binomRatio k * Real.exp (fwd n k) * sigma n ^ ((k:ℝ)/n) *
        √(k:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (forward_product hn hu) (by positivity)) (by positivity)

theorem backward_reference (hr : 50 ≤ r) (hu : 2*r ≤ n) :
    0.88 * Real.exp (-0.073*H n (n-r)) ≤ reference n (n-r) * √(r:ℝ) := by
  have hn : 0 < n := by omega
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hs' : sigma n ^ (((n-r:ℕ):ℝ)/n) * sigma n ^ ((r:ℝ)/n) = sigma n := by
    rw [← Real.rpow_add hs,← add_div,Nat.cast_sub (show r ≤ n by omega), sub_add_cancel,
      div_self (by positivity : (n:ℝ) ≠ 0),Real.rpow_one]
  rw [reference,mul_div_right_comm]
  change _ ≤ weight n (n-r) * _ * _
  refine (backward_exp hn hu).trans ?_
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hs ((r:ℝ)/n))).mp
  calc
    _ = Real.exp (-0.145*r) * sigma n ^ ((r:ℝ)/n) * Real.exp (rev n r) := by ring
    _ ≤ (2*n/π)^r * √(r:ℝ) * Real.exp (rev n r) :=
      mul_le_mul_of_nonneg_right (backward_sigma hr hu) (by positivity)
    _ = ((2*n/π)^r * Real.exp (rev n r) / sigma n) * sigma n * √(r:ℝ) := by field_simp
    _ ≤ weight n (n-r) * sigma n * √(r:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (backward_product hn hu) hs.le) (by positivity)
    _ = _ := by
      conv => lhs; arg 1; arg 2; rw [← hs']
      ring

end Middle

theorem middle_reference_lower (hk : 50 ≤ k) (hr : 50 ≤ n-k) :
    0.49 / √((min k (n-k) : ℕ):ℝ) * Real.exp (-0.073*H n k) ≤ reference n k := by
  have hm : 0 < min k (n-k) := by omega
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rcases le_total k (n-k) with h|h
  · rw [min_eq_left h]
    exact forward_reference (by omega) (by omega)
  · rw [min_eq_right h]
    have hb := backward_reference (n := n) hr (by omega)
    rw [Nat.sub_sub_self (show k ≤ n by omega)] at hb
    exact (mul_le_mul_of_nonneg_right (by norm_num : (0.49:ℝ) ≤ 0.88)
      (by positivity)).trans hb

theorem middle_rationalFactor (hk : 50 ≤ k) (hr : 50 ≤ r) :
    (0.46:ℝ) ≤ (rationalFactor k r : ℝ) := by
  have hk' : (50:ℝ) ≤ k := by exact_mod_cast hk
  have hr' : (50:ℝ) ≤ r := by exact_mod_cast hr
  unfold rationalFactor
  push_cast
  refine le_trans (b := (36/25:ℝ) * (1/(1+(1+1/50)*(1+1/50)/2)-1/3)) (by norm_num) ?_
  gcongr

theorem middle_orders_strong (hk : 50 ≤ k) (hr : 50 ≤ n-k) :
    ∃ f : ℝ → ℝ, Admissible n f ∧
      0.22 / √((min k (n-k) : ℕ):ℝ) * Real.exp (-0.073*H n k) ≤
      |iteratedDeriv k f 0| /
        iteratedDeriv k (fun x => (Polynomial.Chebyshev.T ℝ n).eval x) 1 := by
  obtain ⟨f,hf,he⟩ := first_test_rational (n := n) (k := k) (by omega) (by omega)
  rw [chebyshev_endpoint (by omega) (by omega)]
  have hb := mul_le_mul (middle_reference_lower hk hr) (middle_rationalFactor hk hr)
    (by norm_num) (reference_pos (by omega) (by omega)).le
  refine ⟨f,hf,le_trans ?_ (hb.trans he)⟩
  rw [mul_right_comm _ _ (0.46:ℝ), div_mul_eq_mul_div _ _ (0.46:ℝ)]
  gcongr
  norm_num

theorem middle_orders_exponential (hk : 50 ≤ k) (hr : 50 ≤ n-k) :
    ∃ f : ℝ → ℝ, Admissible n f ∧
      0.20 / √((min k (n-k) : ℕ):ℝ) * Real.exp (-0.073*H n k) ≤
      |iteratedDeriv k f 0| /
        iteratedDeriv k (fun x => (Polynomial.Chebyshev.T ℝ n).eval x) 1 := by
  obtain ⟨f,hf,he⟩ := middle_orders_strong hk hr
  refine ⟨f,hf,le_trans ?_ he⟩
  gcongr
  norm_num

#print axioms middle_reference_lower
#print axioms middle_orders_strong
#print axioms middle_orders_exponential

end KiwiLean.R411
