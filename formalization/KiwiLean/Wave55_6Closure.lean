module

public import KiwiLean.Wave55_6

@[expose] public section

namespace KiwiLean.Wave55_6

theorem wave55_6_ranked_closure (X : Set ℕ) (h1 : 1 ∈ X) :
    ∃ A : ℕ → Set ℤ, StrictAnti A ∧ (⋂ q : ℕ, A q).Nonempty ∧
      ∀ k : ℕ, 1 ≤ k → ((sumset k (⋂ q : ℕ, A q) = ⋂ q : ℕ, sumset k (A q)) ↔ k ∈ X) :=
  integer_sumset_spectrum X h1

#print axioms wave55_6_ranked_closure

end KiwiLean.Wave55_6
