import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The uniform weighted conclusion from a compact window and one extra power

The parameter sets may depend on the mesh. The tail bound is an explicit input,
not an assertion about the actual cluster probabilities.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R404

theorem weighted_window_of_decay (H C : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (admissible : ℕ → Set ℝ) (scaled : ℕ → ℝ → ℝ) (profile : ℝ → ℝ)
    (window : ∀ R ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ admissible n,
      |x| ≤ R → |scaled n x - profile x| ≤ ε)
    (tail : ∀ n : ℕ, ∀ x ∈ admissible n, 1 ≤ |x| →
      |scaled n x - profile x| ≤ C * (1+|x|) ^ (-(H+1))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ admissible n,
      (1+|x|) ^ H * |scaled n x - profile x| ≤ ε := by
  intro ε hε
  let R : ℝ := 1 + C / ε
  have hR : 1 ≤ R := le_add_of_nonneg_right (div_nonneg hC hε.le)
  let W : ℝ := (1+R) ^ H
  have hW : 0 < W := Real.rpow_pos_of_pos (by linarith only [hR]) _
  obtain ⟨N,hN⟩ := window R (ε/W) (div_pos hε hW)
  refine ⟨N,?_⟩
  intro n hn x hx
  have hx0 : 0 < 1+|x| := by positivity
  by_cases h : |x| ≤ R
  · have hweight : (1+|x|) ^ H ≤ W :=
      Real.rpow_le_rpow hx0.le (add_le_add_right h 1) hH
    calc
      _ ≤ W * |scaled n x - profile x| :=
        mul_le_mul_of_nonneg_right hweight (abs_nonneg _)
      _ ≤ W * (ε/W) := mul_le_mul_of_nonneg_left (hN n hn x hx h) hW.le
      _ = ε := by rw [mul_div_cancel₀ _ hW.ne']
  · have hx1 : 1 ≤ |x| := hR.trans (le_of_not_ge h)
    calc
      _ ≤ (1+|x|) ^ H * (C * (1+|x|) ^ (-(H+1))) :=
        mul_le_mul_of_nonneg_left (tail n x hx hx1) (Real.rpow_nonneg hx0.le _)
      _ = C / (1 + |x|) := by
        rw [mul_left_comm, ← Real.rpow_add hx0, show H + -(H+1) = -1 by ring,
          Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ ε := (div_le_iff₀ hx0).2 (by
        have hR' : R ≤ |x| := le_of_not_ge h
        have hL : C / ε ≤ 1 + |x| := by dsimp [R] at hR'; linarith only [hR']
        exact mul_comm ε (1+|x|) ▸ (div_le_iff₀ hε).1 hL)

/-- The weighted conclusion also follows from separate decay rates for the
approximants and the limiting profile. -/
theorem weighted_window_of_separate_decay (H C₁ C₂ : ℝ) (hH : 0 ≤ H)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (admissible : ℕ → Set ℝ) (scaled : ℕ → ℝ → ℝ) (profile : ℝ → ℝ)
    (window : ∀ R ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ admissible n,
      |x| ≤ R → |scaled n x - profile x| ≤ ε)
    (finiteTail : ∀ n : ℕ, ∀ x ∈ admissible n, 1 ≤ |x| →
      |scaled n x| ≤ C₁ * (1+|x|) ^ (-(H+1)))
    (profileTail : ∀ x : ℝ, 1 ≤ |x| →
      |profile x| ≤ C₂ * (1+|x|) ^ (-(H+1))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ admissible n,
      (1+|x|) ^ H * |scaled n x - profile x| ≤ ε := by
  refine weighted_window_of_decay H (C₁+C₂) hH (add_nonneg hC₁ hC₂)
    admissible scaled profile window ?_
  intro n x hx hx'
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (finiteTail n x hx hx') (profileTail x hx'))

/-- The limiting profile inherits the tail bound from the actual finite
approximants when every fixed real parameter is eventually admissible. -/
theorem weighted_window_of_finite_decay (H C : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (admissible : ℕ → Set ℝ) (scaled : ℕ → ℝ → ℝ) (profile : ℝ → ℝ)
    (accessible : ∀ x : ℝ, ∃ N : ℕ, ∀ n ≥ N, x ∈ admissible n)
    (window : ∀ R ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ admissible n,
      |x| ≤ R → |scaled n x - profile x| ≤ ε)
    (finiteTail : ∀ n : ℕ, ∀ x ∈ admissible n, 1 ≤ |x| →
      |scaled n x| ≤ C * (1+|x|) ^ (-(H+1))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ admissible n,
      (1+|x|) ^ H * |scaled n x - profile x| ≤ ε := by
  refine weighted_window_of_separate_decay H C C hH hC hC admissible scaled profile
    window finiteTail ?_
  intro x hx
  let L : ℝ := C * (1+|x|) ^ (-(H+1))
  change |profile x| ≤ L
  by_contra! h
  have hε : 0 < (|profile x|-L)/2 := by linarith only [h]
  obtain ⟨N,hN⟩ := window |x| ((|profile x|-L)/2) hε
  obtain ⟨N',hN'⟩ := accessible x
  let n := max N N'
  have hn := hN' n (le_max_right _ _)
  have he := hN n (le_max_left _ _) x hn le_rfl
  have hb : |scaled n x| ≤ L := finiteTail n x hn hx
  have ht : |profile x| ≤ |profile x - scaled n x| + |scaled n x| :=
    abs_sub_abs_le_abs_sub _ _ |> sub_le_iff_le_add.mp
  rw [abs_sub_comm] at ht
  linarith only [he,hb,ht,h]

#print axioms weighted_window_of_decay
#print axioms weighted_window_of_separate_decay
#print axioms weighted_window_of_finite_decay

end KiwiLean.R404
