import Mathlib.Tactic

namespace KiwiLean.Wave1_1

/-- A relative volume sandwich over the two dilations yields a linear
relative error. A loose dimension-only constant is sufficient. -/
theorem relative_error_of_dilation_bounds (d : ℕ) (δ x : ℝ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hlo : (1 - δ) ^ d ≤ x) (hhi : x ≤ (1 + δ) ^ d) :
    |x - 1| ≤ (2 : ℝ) ^ d * δ := by
  have hpos : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
  have hp (n : ℕ) :
      1 - (1 - δ) ^ n ≤ (2 : ℝ) ^ n * δ ∧
      (1 + δ) ^ n - 1 ≤ (2 : ℝ) ^ n * δ := by
    induction n with
    | zero => simp [hδ]
    | succ n ih =>
      rw [pow_succ, pow_succ, pow_succ]
      have h₀ : 0 ≤ (1-δ)^n := pow_nonneg hpos _
      have h₁ : (1-δ)^n ≤ 1 := by
        calc
          (1-δ)^n ≤ (1 : ℝ)^n := pow_le_pow_left₀ hpos (by linarith) _
          _ = 1 := one_pow _
      have h₂ : (1+δ)^n ≤ (2 : ℝ)^n :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have h₃ : (1 : ℝ) ≤ (2 : ℝ)^n := by
        simpa only [one_pow] using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num)
          (show (1 : ℝ) ≤ 2 by norm_num) n
      constructor
      · have t₁ := mul_le_mul_of_nonneg_right h₁ hδ
        have t₂ := mul_le_mul_of_nonneg_right h₃ hδ
        nlinarith [ih.1]
      · have t := mul_le_mul_of_nonneg_right h₂ hδ
        nlinarith [ih.2]
  exact abs_le.mpr ⟨by linarith [(hp d).1], by linarith [(hp d).2]⟩

#print axioms relative_error_of_dilation_bounds
end KiwiLean.Wave1_1

