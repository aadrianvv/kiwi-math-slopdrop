import KiwiLean.Wave52_8

namespace KiwiLean.Wave52_8

theorem wave52_8_ranked_closure :
    (∀ (T : ℚ), 0 < T →
      (LatticePrism 4 T ↔ LatticePrism 3 T) ∧
      (LatticePrism 4 T ↔ ∃ s r : ℚ, 2*T = s^2+3*r^2)) ∧
    ∀ n : ℕ, LatticePrism n 1 ↔ 5 ≤ n :=
  ⟨fun _ hT => lattice_ratio_classification hT, uniform_dimension⟩

#print axioms wave52_8_ranked_closure

end KiwiLean.Wave52_8
