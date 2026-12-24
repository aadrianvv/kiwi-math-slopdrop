import KiwiLean.R411.FractionalUniform
import KiwiLean.R411.FirstEndpoint

/-! # Dilation of Karlin's fractional test

The denominator in (18) follows from scaling with the two distinct
half-line bounds `F` and `G`. All scale factors are strictly positive in
the range where the fractional estimate is used.
-/

noncomputable section
namespace KiwiLean.R411

open Real Spline

def secondFactor (n k : ℕ) (z : ℝ) :=
  let R := coeff n (k-1) / coeff n k
  let S := coeff n k / coeff n (k+1)
  let Δ := z*(S-R)/(1+z*S)
  let α := (k : ℝ)/n
  √R * (1-4*√Δ/π) /
    ((1+z*R)^(3/2 : ℝ) * fractionalF n z ^ (1-α) * fractionalG n z ^ α)

theorem fractionalF_pos {n : ℕ} (hn : 0 < n) (z : ℝ) : 0 < fractionalF n z := by
  unfold fractionalF
  exact mul_pos (by positivity) (add_pos_of_nonneg_of_pos (by positivity) (by positivity))

theorem fractionalG_pos {n : ℕ} (hn : 1 < n) {z : ℝ} (hz : 0 < z) : 0 < fractionalG n z := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have : 0 < (n : ℝ)-1 := sub_pos.mpr hn'
  unfold fractionalG
  exact lt_min (by positivity) (by positivity)

/-- The scaled endpoint inequality, applicable to any smooth witness of
the fractional test with its two uniform norm bounds. -/
theorem scaled_second_test {n i : ℕ} {z : ℝ} (hn : 11 ≤ n) (hi : i+2 < n) (hz : 0 < z)
    (htest :
      let R := coeff n i / coeff n (i+1)
      let S := coeff n (i+1) / coeff n (i+2)
      let Δ := z*(S-R)/(1+z*S)
      ∃ f : ℝ → ℝ, ContDiff ℝ n f ∧ (∀ t : ℝ, 0 ≤ t → |f t| ≤ fractionalF n z) ∧
        (∀ t : ℝ, 0 ≤ t → |iteratedDeriv n f t| ≤ fractionalG n z) ∧
        √R * (1-4*√Δ/π) / (1+z*R)^(3/2 : ℝ) ≤
          |iteratedDeriv (i+1) f 0| / coeff n (i+1)) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ reference n (i+1) * secondFactor n (i+1) z ≤
      |iteratedDeriv (i+1) f 0| / D n (i+1) := by
  obtain ⟨g, hd, hf, hg, he⟩ := htest
  have hn' : 0 < n := by omega
  have hk : i+1 ≤ n := by omega
  have hp := fractionalF_pos hn' z
  have hq := fractionalG_pos (n := n) (by omega) hz
  have hc := coeff_pos hk
  let α := ((i+1 : ℕ) : ℝ)/n
  let B := fractionalF n z ^ (1-α) * fractionalG n z ^ α
  have hB : 0 < B := by unfold B; positivity
  refine ⟨_, dilate_admissible hn' hp hq hd hf hg, ?_⟩
  rw [dilate_at_zero hk hp hq hd]
  refine le_trans (mul_le_mul_of_nonneg_left
    (show secondFactor n (i+1) z ≤ (|iteratedDeriv (i+1) g 0| / coeff n (i+1)) / B from ?_)
    (reference_pos hk hn').le) (le_of_eq ?_)
  · unfold secondFactor
    dsimp only [Nat.add_sub_cancel]
    rw [mul_assoc, ← div_div]
    exact div_le_div_of_nonneg_right he hB.le
  · unfold reference B α
    field_simp

#print axioms scaled_second_test

end KiwiLean.R411
