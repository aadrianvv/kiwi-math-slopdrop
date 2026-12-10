module

public import KiwiLean.Audit2_3Exact
public import KiwiLean.Audit2_3Necklace
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Positivity

/-! The degree-six case of Merino–Noble–Ramírez-Ibáñez–Villarroel,
Conjecture 5.6, for every positive number of variables. -/
public section
namespace KiwiLean.Audit2_3

variable (n : ℕ) [NeZero n]

private theorem color_budget_normalized :
    144 * (colorClass n).card = quinticWeightPolynomial n + necklaceCharge n := by
  have h := fractional_budget_exact (colorClass n) (colorClass_multiplicity n)
  rw [totalQuinticWeight_eq_polynomial, ZMod.card, colorClass_sexticCharges_eq] at h
  exact h

/-- The actual minimum cover size equals the smallest color class and the
degree-six Möbius necklace formula for every positive order. -/
theorem sextic_minimum_cover :
    minimumCover n = minimumColorClass n ∧
    minimumCover n = (colorClass n).card ∧
    (minimumCover n : ℤ) = L2 n := by
  refine ⟨minimumCover_eq_minimumColorClass n, minimumCover_eq_colorClass_card n, ?_⟩
  rw [minimumCover_eq_colorClass_card]
  exact necklace_eq_of_weighted_count (color_budget_normalized n)

/-- The same formula over the rationals, with the exact denominator n+6. -/
theorem sextic_minimum_cover_rational :
    (minimumCover n : ℚ) = (necklaceNumerator n : ℚ) / ((n : ℚ) + 6) := by
  rw [minimumCover_eq_colorClass_card]
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast necklaceNumerator_eq_mul_of_weighted_count (color_budget_normalized n)

#print axioms sextic_minimum_cover
#print axioms sextic_minimum_cover_rational
end KiwiLean.Audit2_3
