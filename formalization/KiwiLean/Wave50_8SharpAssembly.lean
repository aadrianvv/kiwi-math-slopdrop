module
public import KiwiLean.Wave50_8

public section
namespace KiwiLean.Wave50_8
open Filter Wave50_8DivisorLimit

/-- Pass from the two pointwise alternatives to the sharp maximum, retaining parity. -/
theorem sharp_max_of_pointwise (K : ℕ)
    (hlower : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) - 1) ≤ maximumError beta betaCycle n)
    (hpoint : ∀ᶠ n : ℕ in atTop, ∀ I ∈ nontrivialCuts n,
      relativeError beta betaCycle n I = 1 / ((n : ℝ) - 1) ∨
      relativeError beta betaCycle n I ≤
        (if 2 ∣ n then 1 / ((n : ℝ) - 3) else 0) + K / (n : ℝ)^2) :
    ∀ᶠ n : ℕ in atTop,
      (1 / ((n : ℝ) - 1) ≤ maximumError beta betaCycle n ∧
       maximumError beta betaCycle n ≤ 1 / (n : ℝ) + (K + 6 : ℝ) / (n : ℝ)^2) ∧
      (Odd n → maximumError beta betaCycle n = 1 / ((n : ℝ) - 1)) := by
  filter_upwards [hlower, hpoint, eventually_ge_atTop (max 6 K)] with n hl hp hn
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast (le_max_left 6 K).trans hn
  have hnK : (K : ℝ) ≤ n := by exact_mod_cast (le_max_right 6 K).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n-1 := by linarith
  have hn3 : (0 : ℝ) < n-3 := by linarith
  have h13 : 1 / ((n : ℝ)-1) ≤ 1 / ((n : ℝ)-3) :=
    one_div_le_one_div_of_le hn3 (by linarith)
  have h3 : 1 / ((n : ℝ)-3) ≤ 1 / (n : ℝ) + 6 / (n : ℝ)^2 := by
    field_simp
    nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hn6)]
  have hs := nontrivialCuts_nonempty (n := n) (by omega)
  rw [maximumError, dite_eq_left hs] at hl ⊢
  constructor
  · refine ⟨hl, Finset.sup'_le _ _ ?_⟩
    intro I hI
    rcases hp I hI with h | h
    · rw [h]
      calc
        _ ≤ _ := h13.trans h3
        _ ≤ _ := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) K]
    · have hh : (if 2 ∣ n then 1 / ((n : ℝ)-3) else 0) ≤ 1 / ((n : ℝ)-3) := by
        split <;> first | exact le_rfl | positivity
      calc
        _ ≤ _ := h
        _ ≤ (1 / (n : ℝ) + 6 / (n : ℝ)^2) + K / (n : ℝ)^2 := by gcongr; exact hh.trans h3
        _ = _ := by ring
  · intro ho
    refine le_antisymm (Finset.sup'_le _ _ ?_) hl
    intro I hI
    rcases hp I hI with h | h
    · exact h.le
    · have hnd : ¬ 2 ∣ n := by obtain ⟨j,hj⟩ := ho; omega
      simp only [ite_eq_right hnd, zero_add] at h
      refine h.trans ((div_le_div_of_nonneg_right hnK (sq_nonneg _)).trans ?_)
      have he : (n : ℝ) / (n : ℝ)^2 = 1 / (n : ℝ) := by field_simp
      rw [he]
      exact one_div_le_one_div_of_le hn1 (by linarith)
end KiwiLean.Wave50_8
