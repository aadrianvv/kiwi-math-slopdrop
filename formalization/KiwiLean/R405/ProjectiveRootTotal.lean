import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits

namespace KiwiLean.R405
open Polynomial
open scoped Polynomial
noncomputable section
variable {F : Type*} [Field F]

/-- At the reciprocal origin exactly the missing homogeneous degree is read;
no correction term is guessed from the affine chart. -/
theorem reflect_origin_root_order (n : ℕ) (P : F[X])
    (hP : P ≠ 0) (hd : P.natDegree ≤ n) :
    (reflect n P).rootMultiplicity 0 = n-P.natDegree := by
  let k := n-P.natDegree
  have hc : (reflect n P).coeff k ≠ 0 := by
    rw [coeff_reflect,revAt_le (show k≤n by omega)]
    have H : n-k=P.natDegree := by dsimp [k]; omega
    rw [H,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hP
  have hr : reflect n P ≠ 0 := fun h => hc (by rw [h,coeff_zero])
  rw [rootMultiplicity_eq_natTrailingDegree']
  apply le_antisymm (natTrailingDegree_le_of_ne_zero hc)
  apply le_natTrailingDegree hr
  intro i hi
  rw [coeff_reflect,revAt_le (show i≤n by dsimp [k] at hi; omega)]
  exact coeff_eq_zero_of_natDegree_lt (by dsimp [k] at hi; omega)

/-- Projective zero count in the two genuine homogeneous charts: the affine
roots are counted with multiplicity and the remaining debit is the root
order of the actual reciprocal polynomial at the origin. -/
theorem projective_root_total [DecidableEq F] (n : ℕ) (P : F[X])
    (hP : P ≠ 0) (hd : P.natDegree ≤ n) (hSplit : P.Splits) :
    (∑ z ∈ P.roots.toFinset, P.rootMultiplicity z) +
      (reflect n P).rootMultiplicity 0 = n := by
  classical
  rw [reflect_origin_root_order n P hP hd]
  have H : (∑ z ∈ P.roots.toFinset, P.rootMultiplicity z) = P.natDegree := by
    simp_rw [← count_roots]
    rw [Multiset.toFinset_sum_count_eq,← hSplit.natDegree_eq_card_roots]
  rw [H]
  omega

#print axioms reflect_origin_root_order
#print axioms projective_root_total
end
end KiwiLean.R405
