module

public import KiwiLean.P7a.Basic

/-! Uniform choices of the rectangle cutoff and the lower threshold on the order
of the graph for the fixed-deficit lower bound. -/

@[expose] public section
namespace KiwiLean.P7a
open Finset Filter

/-- Choose a tolerance smaller than every positive membership gap for the
bounded set of possible rectangle counts. -/
lemma tolerances {q K : ℝ} (k : ℕ) (hq : 0 < q) (hK : 1 ≤ K) :
    ∃ ε D : ℝ, 0 < ε ∧ 8 * ε ≤ q ∧ 1 ≤ D ∧ K ≤ D * ε ∧
      (((k : ℝ) + 1) * (4 + K) + K) * ε < q / 2 ∧
      ∀ r : ℕ, (r : ℝ) ≤ K → (r : ℝ) * q < k + 1 →
        (((k : ℝ) + 1) * (4 + K) + K) * ε < ((k : ℝ) + 1 - r * q) / 2 := by
  let s := (Iic ⌊K⌋₊).filter fun r : ℕ ↦ (r : ℝ) * q < k + 1
  have hs : s.Nonempty := by
    refine ⟨0, mem_filter.mpr ⟨mem_Iic.mpr (Nat.zero_le _), ?_⟩⟩
    rw [Nat.cast_zero, zero_mul]
    positivity
  let m := s.max' hs
  have hm : (m : ℝ) * q < k + 1 := (mem_filter.mp (s.max'_mem hs)).2
  let δ := min (q / 2) (((k : ℝ) + 1 - m * q) / 2)
  have hδ : 0 < δ := lt_min (by positivity) (half_pos (sub_pos.mpr hm))
  let C := ((k : ℝ) + 1) * (4 + K) + K
  have hC : 0 < C := by
    have : 0 < K := zero_lt_one.trans_le hK
    unfold C
    positivity
  obtain ⟨ε, hε, h⟩ := exists_between (lt_min (by positivity : 0 < q / 8) (div_pos hδ hC))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
  obtain ⟨h₃, h₄⟩ := lt_min_iff.mp ((lt_div_iff₀' hC).mp h₂)
  refine ⟨ε, max 1 (K / ε), hε, by linarith only [h₁], le_max_left _ _,
    (div_le_iff₀ hε).mp (le_max_right _ _), h₃, ?_⟩
  intro r hr hrq
  have hrm : r ≤ m := s.le_max' r (mem_filter.mpr ⟨mem_Iic.mpr (Nat.le_floor hr), hrq⟩)
  have hle := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrm) hq.le
  exact h₄.trans_le (by linarith only [hle])

/-- The order bounds needed after the cutoff, the square-root shift, and
the additive error have been fixed. -/
theorem large_enough {q ε : ℝ} (K D L H : ℝ) (hq : 0 < q) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧ K ^ 2 ≤ (n : ℝ) ∧ K * D ≤ ε * n ∧
      K * n ≤ (ε * n) ^ 2 ∧ L * Real.sqrt n + H ≤ q * n / 4 := by
  have large (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ (n : ℝ) := by
    filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    exact (Nat.le_ceil x).trans (Nat.cast_le.mpr hn)
  filter_upwards [large 1, large (K ^ 2), large (K * D / ε), large (K / ε ^ 2),
    large ((16 * L ^ 2 + 8 * q * H) / q ^ 2)] with n hn hK hD hε hL
  refine ⟨zero_lt_one.trans_le hn, hK, (div_le_iff₀' he).mp hD, ?_, ?_⟩
  · rw [mul_pow, sq (n : ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' (sq_pos_of_pos he)).mp hε)
      (Nat.cast_nonneg _)
  · have hs := sq_nonneg (q * Real.sqrt n - 4 * L)
    rw [sub_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hs
    apply (mul_le_mul_iff_right₀ hq).mp
    linarith only [hs, (div_le_iff₀' (sq_pos_of_pos hq)).mp hL]

end KiwiLean.P7a
