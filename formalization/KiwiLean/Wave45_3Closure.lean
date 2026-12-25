import KiwiLean.Wave45_3Support.Runtime

namespace KiwiLean.Wave45_3

open scoped BigOperators

theorem wave45_3_ranked_closure {n : ℕ} (hn : 0 < n) :
    (∀ e : Fin (n+1) ↪o Fin (n*n+1),
      UniqueMonotoneAt e ↔ ∃ c : Fin n, Bounds c e) ∧
    Fintype.card {e : Fin (n+1) ↪o Fin (n*n+1) // UniqueMonotoneAt e} =
      ∑ c : Fin n, (tabulatedCount c c - if c.val = 0 then 0 else tabulatedCount c (prev c)) ∧
    countRolling n =
      Fintype.card {e : Fin (n+1) ↪o Fin (n*n+1) // UniqueMonotoneAt e} ∧
    countArithmetic n ≤ 47 * n^4 := by
  exact ⟨monotone_position_characterization hn, count_unique_positions hn,
    countRolling_correct hn, countArithmetic_quartic hn⟩

#print axioms wave45_3_ranked_closure

end KiwiLean.Wave45_3
