import KiwiLean.Wave19_1Exact

namespace KiwiLean.Wave19_1

theorem wave19_1_ranked_closure :
    (∀ (H : Type*) [Group H] [Fintype H] (regular : Bool) (N : ℕ),
      N ∈ TriangulationDenominators H regular ↔ 0 < N ∧ Fintype.card H ∣ N) ∧
    (∀ (H : Type*) [Group H] [Fintype H] (regular : Bool),
      IsLeast (TriangulationDenominators H regular) (Fintype.card H)) ∧
    ∀ B : ℕ, ∃ r : ℕ,
      Monoid.exponent (ElementaryRegular 2 r × ElementaryRegular 2 r) = 2 ∧
      2^r ∈ TriangulationDenominators (ElementaryRegular 2 r) true ∧
      ∀ N ∈ TriangulationDenominators (ElementaryRegular 2 r) false, B * 2 < N := by
  refine ⟨?_, ?_, stapledon_unbounded_denominator_ratio⟩
  · intro H _ _ regular N
    exact mem_triangulationDenominators_iff H regular N
  · intro H _ _ regular
    exact least_triangulationDenominator H regular

#print axioms wave19_1_ranked_closure

end KiwiLean.Wave19_1
