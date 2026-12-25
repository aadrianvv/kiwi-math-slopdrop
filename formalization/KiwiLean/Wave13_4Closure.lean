import KiwiLean.Wave13_4

open Finset Matrix
open scoped PowerSeries RatFunc LaurentSeries

namespace KiwiLean.Wave13_4

theorem wave13_4_ranked_closure :
    (∀ k n : ℕ, 0 < k → (sortableInversions k n).card = (acceptedWords k n).card) ∧
    (∀ k : ℕ, 0 < k → IsAlgebraic (RatFunc ℚ)
      (algebraMap ℚ⟦X⟧ ℚ⸨X⸩ (sortableSeries k))) ∧
    (∀ k : ℕ, 0 < k →
      let E := actualTransfer (k := k) true
      let U := PowerSeries.C.mapMatrix (transitionMatrix k true)
      sortableSeries k = ∑ t ∈ acceptedStates k,
        ((1 - (PowerSeries.X : ℚ⟦X⟧) • (E * U))⁻¹ * E) PopState.initial t) ∧
    (∀ k : ℕ, ∀ E : Matrix (PopState k) (PopState k) ℚ⟦X⟧,
      E = 1 + (PowerSeries.X : ℚ⟦X⟧) •
        (PowerSeries.C.mapMatrix (transitionMatrix k true) * E *
          PowerSeries.C.mapMatrix (transitionMatrix k false) * E) →
        E = actualTransfer true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k n hk
    exact sortable_count_eq_walk_count k n hk
  · intro k hk
    exact sortableSeries_algebraic k hk
  · intro k hk
    exact sortableSeries_transfer k hk
  · intro k E hE
    exact excursion_eq_unique k E hE

#print axioms sortable_count_eq_walk_count
#print axioms wave13_4_ranked_closure

end KiwiLean.Wave13_4
