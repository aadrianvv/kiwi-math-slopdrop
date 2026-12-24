module

public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The harmonic sum of endpoint errors in a forest split

After weighting the squared count error at position i by (k-i)⁻²,
its variance term leaves a single harmonic factor. -/

@[expose] public section

namespace KiwiLean.P5a.Query
open Finset Real

theorem reverse_harmonic_le (k : ℕ) :
    (∑ i ∈ range k, ((k : ℝ) - i)⁻¹) ≤ 1 + log k := by
  apply le_trans _ (harmonic_le_one_add_log k)
  unfold harmonic
  rw [Rat.cast_sum, ← sum_range_reflect]
  apply le_of_eq (sum_congr rfl _)
  intro i hi
  have hi' := mem_range.mp hi
  rw [Rat.cast_inv, Rat.cast_natCast]
  congr 1
  rw [sub_eq_iff_eq_add]
  exact_mod_cast (show k = i + 1 + (k - 1 - i) by omega)

private theorem endpoint_div_sq {a n : ℝ} (k m T : ℝ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    (k ^ 2 + m * a * n * T + a ^ 2 * T ^ 2) / n ^ 2 ≤
      a ^ 2 * (k ^ 2 + T ^ 2) + m * a * T * n⁻¹ := by
  have hn' := zero_lt_one.trans_le hn
  have h₁ : k ^ 2 + a ^ 2 * T ^ 2 ≤ a ^ 2 * (k ^ 2 + T ^ 2) := by
    have h₂ := mul_le_mul_of_nonneg_right (one_le_pow₀ ha (n := 2)) (sq_nonneg k)
    linarith only [h₂]
  have h₂ := le_mul_of_one_le_right (show 0 ≤ a ^ 2 * (k ^ 2 + T ^ 2) by positivity)
    (one_le_pow₀ hn (n := 2))
  apply (div_le_iff₀ (by positivity)).mpr
  rw [add_mul, mul_assoc (m * a * T), show n⁻¹ * n ^ 2 = n by field_simp]
  linarith only [h₁, h₂]

/-- Normalize the accumulated row errors by the child width and the
number of children. No independence of the different errors is required. -/
theorem weighted_endpoint_sum {k : ℕ} {a m D T C : ℝ} {v : ℕ → ℝ}
    (hk : 0 < k) (ha : 1 ≤ a) (hm : m = D * k * a) (hD : 0 ≤ D)
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hv : ∀ i < k, v i ≤ C * ((k : ℝ) ^ 2 + m * a * ((k : ℝ) - i) * T + a ^ 2 * T ^ 2)) :
    36 / a ^ 2 * (∑ i ∈ range k, v i / ((k : ℝ) - i) ^ 2) / k ≤
      36 * C * ((k : ℝ) ^ 2 + D * T * (1 + log k) + T ^ 2) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hm₀ : 0 ≤ m := by rw [hm]; positivity
  have h₁ (i : ℕ) (hi : i ∈ range k) :
      v i / ((k : ℝ) - i) ^ 2 ≤
        C * (a ^ 2 * ((k : ℝ) ^ 2 + T ^ 2) + m * a * T * ((k : ℝ) - i)⁻¹) := by
    have hi' := mem_range.mp hi
    have hn : 1 ≤ (k : ℝ) - i := by
      rw [le_sub_iff_add_le', add_comm]
      exact_mod_cast (show 1 + i ≤ k by omega)
    refine le_trans (div_le_div_of_nonneg_right (hv i hi') (sq_nonneg _)) ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (endpoint_div_sq k m T ha hn) hC
  have h₂ := sum_le_sum h₁
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (reverse_harmonic_le k)
    (show 0 ≤ m * a * T by positivity)
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left (add_le_add_right h₃ _) hC)
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ (by positivity))
    (by positivity))
  rw [hm]
  apply le_of_eq
  field_simp
  ring

end KiwiLean.P5a.Query
