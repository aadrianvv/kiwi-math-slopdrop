module

public import KiwiLean.Wave56_7Formula
public import KiwiLean.Wave56_7Cayley
public import KiwiLean.Wave56_7Roots
import Mathlib.Tactic.NormNum

/-! The same coefficient polynomial is used in the finite and analytic ranges. -/

@[expose] public section
namespace KiwiLean.Wave56_7
open Polynomial

theorem formulaOrd_eq_west6 {j : ℕ} (hj : 1 ≤ j) :
    formulaOrd j = west6Poly (j+5) := by
  rw [west6Poly_eq_zhang (by omega)]
  simp only [formulaOrd,zhangExpression,Nat.cast_add,Nat.cast_ofNat]
  rw [eulerianPoly_eq_eulerOrd (by omega), eulerianPoly_eq_eulerOrd (by omega),
    eulerianPoly_eq_eulerOrd (by omega), eulerianPoly_eq_eulerOrd (by omega)]
  rfl

theorem actual_five_distinct_negative_roots : DistinctNegativeRoots (westDescentPoly 5 1) 4 := by
  rw [westDescentPoly_five]
  exact west5_quartic_distinct_negative_roots

#print axioms formulaOrd_eq_west6
#print axioms actual_five_distinct_negative_roots
end KiwiLean.Wave56_7
