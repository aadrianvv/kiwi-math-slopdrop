import KiwiLean.R411.HalfLineKernel

/-! # Monotonicity in the Laplace variable

Symmetrizing the two copies of the numerator in (14) proves that each
normalized jet decreases with the scale, without differentiating a quotient.
-/

namespace KiwiLean.R411

open Finset

private theorem kernel_column {n i j l : ℕ} (hi : i < n) (hjl : j ≤ l) (hl : l ≤ n) :
    kernel n i l ≤ kernel n i j := by
  rcases hl.eq_or_lt with rfl | hl
  · have hn : 0 < l := by omega
    rw [kernel_last hn]
    by_cases h : j = l
    · simp [h, hn]
    · have hj : j < l := by omega
      rw [kernel_tan hi hj, add_comm]
      have hp (k : ℕ) (hk : k < l) : 0 ≤ Real.tan (ang l k) := by
        apply Real.tan_nonneg_of_nonneg_of_le_pi_div_two
        · unfold ang; positivity
        rw [← ang_self hn]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le)
          (by positivity : 0 ≤ Real.pi / (2 * (l : ℝ)))
      have ht := mul_nonneg (hp i hi) (hp j hj)
      positivity
  · have hj : j < n := by omega
    have hh := kernel_antitone hjl hl hi.le
    rw [kernel_tan hl hi, kernel_tan hj hi] at hh
    rw [kernel_tan hi hl, kernel_tan hi hj, mul_comm (Real.tan (ang n i)),
      mul_comm (Real.tan (ang n i))]
    exact hh

/-- Monotonicity of the normalized rational jets on the full nonnegative ray. -/
theorem laplaceJet_antitone_scale {n i : ℕ} (hi : i < n) {z w : ℝ} (hz : 0 ≤ z)
    (hzw : z ≤ w) :
    laplaceJet n w i / coeff n i ≤ laplaceJet n z i / coeff n i := by
  have hw := hz.trans hzw
  rw [normalized_laplaceJet hi hw, normalized_laplaceJet hi hz]
  apply (div_le_div_iff₀ (denom_pos hw) (denom_pos hz)).mpr
  let a := fun j => coeff n j * z^j
  let b := fun j => coeff n j * w^j
  let K := kernel n i
  let s := range (n+1)
  have he (j l : ℕ) (hjl : j ≤ l) (hl : l ≤ n) :
      0 ≤ (K j - K l) * (a j * b l - a l * b j) := by
    refine mul_nonneg (sub_nonneg.mpr (kernel_column hi hjl hl)) (sub_nonneg.mpr ?_)
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzw (l-j))
      (show 0 ≤ coeff n j * coeff n l * z^j * w^j from
        mul_nonneg (mul_nonneg (mul_nonneg (coeff_pos (by omega)).le
          (coeff_pos hl).le) (pow_nonneg hz _)) (pow_nonneg hw _))
    unfold a b
    rw [show z^l = z^j * z^(l-j) by rw [← pow_add, Nat.add_sub_of_le hjl],
      show w^l = w^j * w^(l-j) by rw [← pow_add, Nat.add_sub_of_le hjl]]
    linarith only [hp]
  have hs : (∑ j ∈ s, b j * K j) * (∑ l ∈ s, a l) +
      (∑ j ∈ s, a j) * (∑ l ∈ s, b l * K l) ≤
      (∑ j ∈ s, a j * K j) * (∑ l ∈ s, b l) +
      (∑ j ∈ s, b j) * (∑ l ∈ s, a l * K l) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    apply Finset.sum_le_sum
    intro l hl
    have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    have hl' : l ≤ n := Nat.le_of_lt_succ (mem_range.mp hl)
    rcases le_total j l with h | h
    · linarith only [he j l h hl']
    · linarith only [he l j h hj']
  change (∑ j ∈ s, b j * K j) * (∑ l ∈ s, a l) ≤
    (∑ j ∈ s, a j * K j) * (∑ l ∈ s, b l)
  linarith only [hs]

#print axioms laplaceJet_antitone_scale

end KiwiLean.R411
