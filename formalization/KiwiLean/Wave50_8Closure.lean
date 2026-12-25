module

public import KiwiLean.Wave50_8
public import KiwiLean.Wave50_8Sharp

@[expose] public section

namespace KiwiLean.Wave50_8

open Filter Wave50_8DivisorLimit

theorem wave50_8_ranked_closure :
    UniformCycleFraction ∧
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (1 / ((n : ℝ)-1) ≤ maximumError beta betaCycle n ∧
       maximumError beta betaCycle n ≤ 1 / (n : ℝ) + C/(n : ℝ)^2) ∧
      (Odd n → maximumError beta betaCycle n = 1 / ((n : ℝ)-1)) := by
  exact ⟨uniform_cycle_fraction, sharp_uniform_cycle_error⟩

#print axioms uniform_cycle_fraction
#print axioms sharp_uniform_cycle_error
#print axioms wave50_8_ranked_closure

end KiwiLean.Wave50_8
