import KiwiLean.Wave33_1

namespace KiwiLean.Wave33_1

theorem wave33_1_ranked_closure :
    (¬ (∀ n ≥ 1, ∀ i ≥ 1, (count n i = count n 1 ↔ count n (3*i) = count n 3))) ∧
    Nat.Coprime 7 6 ∧ count 7 7 = count 7 1 ∧ count 7 (3*7) ≠ count 7 3 :=
  ⟨pointwise_equivalence_fails, coprime_direction_fails⟩

#print axioms wave33_1_ranked_closure

end KiwiLean.Wave33_1
