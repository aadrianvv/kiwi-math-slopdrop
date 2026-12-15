import KiwiLean.R209.AuxiliaryAdjacentCap
import KiwiLean.R209.FiniteExistence

/-!
# R209: the finite matching-density existence theorem

The direct bad-suffix count supplies the auxiliary word needed by the
checked recursive construction. This theorem establishes mathematical
existence only; it is not the manuscript's deterministic running-time
theorem or a construction of infinite strings.
-/

namespace KiwiLean.R209

theorem exists_finite_density_word {k : ℕ} (positive : 0 < k) (n : ℕ) :
    ∃ word : Fin n → Fin k, WeakMatchingDensityCap (observeFinite word) n
      ((2 : ℝ) ^ (1600 : ℕ) * (k : ℝ) ^ (-2 / 3 : ℝ)) := by
  apply exists_finite_density_word_of_auxiliary _ positive n
  intro p N hp
  obtain ⟨word, cap⟩ := exists_auxiliary_word_adjacent hp N
  exact ⟨word, cap (observeFinite word) (observeFinite_at word)⟩

end KiwiLean.R209
