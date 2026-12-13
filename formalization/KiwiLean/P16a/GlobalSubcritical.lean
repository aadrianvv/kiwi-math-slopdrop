module

public import KiwiLean.P16a.GlobalSubcriticalEnds

/-! Uniform upper bound through the transition point c = 1. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Subcritical
open scoped Nat.Prime

/-- Quantiles control bounded U/J, the transition estimate and monotonicity
control bounded W/U, and the dense equivalent closes the interval between. -/
theorem global_subcritical :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)/2 →
      log ((n:ℝ)/t) ≤ √(log n*log (log n)) →
      (f (π n+t) n:ℝ) ≤ C*globalScale n t := by
  obtain ⟨D,hd,hm⟩ := dense_middle
  let C := max 16 (max (20*(D+1)+1) (8*transitionConstant 1*D))
  have h₁ : 16 ≤ C := le_max_left _ _
  have h₂ : 20*(D+1)+1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 8*transitionConstant 1*D ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,lt_of_lt_of_le (by norm_num) h₁,?_⟩
  filter_upwards [quantile_end hd,hm,transition_end hd,hJ.eventually_ge_atTop 0]
    with n hq hf hw hj t ht ht' hu
  have hp : 0 ≤ globalScale n t := hj.trans ((le_max_left _ _).trans (le_max_left _ _))
  rcases le_total (U n t) (D*J n) with h | h
  · exact (hq t ht ht' h).trans (mul_le_mul_of_nonneg_right h₂ hp)
  rcases le_total (W n) (D*U n t) with h' | h'
  · exact (hw t ht hu h').trans (mul_le_mul_of_nonneg_right h₃ hp)
  have htn : t ≤ n := Nat.cast_le.mp (ht'.trans (half_le_self (by positivity)))
  exact (hf t ⟨ht,htn,h,h'⟩).trans (mul_le_mul_of_nonneg_right h₁ hp)

end KiwiLean.P16a
