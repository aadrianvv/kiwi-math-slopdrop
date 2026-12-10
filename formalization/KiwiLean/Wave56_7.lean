module

public import KiwiLean.Wave56_7FiniteHybrid
public import KiwiLean.Wave56_7LargeComplete
import Mathlib.Tactic.NormNum

/-! The West stack-sortable descent diagonal, including the two base cases. -/

@[expose] public section
namespace KiwiLean.Wave56_7

/-- The explicit coefficient polynomial in Zhang–Kitaev's formula has
its full degree in distinct negative roots. -/
theorem west6_formula_diagonal (check : WestFiniteCheck) {n : ℕ} (hn : 6 ≤ n) :
    DistinctNegativeRoots (west6Poly n) (n-1) := by
  by_cases h : n ≤ 129
  · exact west6_finite_distinct_negative_roots_of_check check hn h
  let j := n-5
  have hj : 125 ≤ j := by dsimp [j]; omega
  have hn' : n = j+5 := by dsimp [j]; omega
  rw [hn']
  exact west6_large hj

/-- The stack-sortable descent polynomial through the published enumeration identity. -/
theorem west_diagonal (check : WestFiniteCheck) (formula : ZhangKitaevFormula) :
    westDescentPoly 4 0 = 1 ∧ ∀ n ≥ 5, DistinctNegativeRoots (westDescentPoly n (n-4)) (n-1) := by
  refine ⟨westDescentPoly_four, fun n hn => ?_⟩
  by_cases h5 : n = 5
  · subst n
    exact actual_five_distinct_negative_roots
  have hlo : 6 ≤ n := by omega
  have h := west6_formula_diagonal check hlo
  rw [west6Poly_eq_six_west formula hlo] at h
  exact h.of_nonzero_scale (by norm_num)

#print axioms west6_formula_diagonal
#print axioms west_diagonal
end KiwiLean.Wave56_7
