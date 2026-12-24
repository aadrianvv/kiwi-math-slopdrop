import KiwiLean.Wave10_4

namespace KiwiLean.Wave10_4

theorem wave10_4_ranked_closure :
    (∀ m : ℕ, 6 ≤ m → 3 ∣ m →
      Fintype.card (Vertex m) = 3*m ∧
      (∀ i j, witness m i j = 0 ∨ witness m i j = 1) ∧
      (∀ i, 3*m-3 ≤ rowDegree (witness m) i ∧
        3*m-3 ≤ rowDegree (witness m).transpose i) ∧
      (witness m).det ≠ 0 ∧ (witness m).permanent = 0 ∧
      ∀ r c a, (edit (witness m) r c a).permanent = 0) ∧
    (∀ (m : ℕ) (b : Fin m),
      rowDegree (witness m) (b,2) = 3*m-3 ∧
      rowDegree (witness m).transpose (b,2) = 3*m-3) ∧
    (∀ (ε : ℝ), 0 < ε → ε < 1/2 → ∀ N : ℕ,
      ∃ m : ℕ, N < Fintype.card (Vertex m) ∧
        (∀ i j, witness m i j = 0 ∨ witness m i j = 1) ∧
        (∀ i, (1/2 + ε) * Fintype.card (Vertex m) < rowDegree (witness m) i ∧
          (1/2 + ε) * Fintype.card (Vertex m) < rowDegree (witness m).transpose i) ∧
        (witness m).det ≠ 0 ∧ (witness m).permanent = 0 ∧
        ∀ r c a, (edit (witness m) r c a).permanent = 0) := by
  refine ⟨fun m hm h3 => dense_counterexample m hm h3, ?_, ?_⟩
  · intro m b
    exact degree_at_last b
  · intro ε hpos hε N
    exact arbitrarily_dense_counterexamples ε hpos hε N

#print axioms wave10_4_ranked_closure

end KiwiLean.Wave10_4
