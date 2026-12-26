import KiwiLean.R405.FlatDivisorMultiplier
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Affine polynomial degree of the genuine spherical divisor
The mark at infinity contributes to the total debit but not to the polynomial
degree. There is no assumption that infinity is regular. -/
namespace KiwiLean.R405.FlatDifferential
open Set Polynomial
open scoped OnePoint Polynomial
noncomputable section
local notation "S" => OnePoint ℂ

theorem finite_word_degree_le (T : Finset S) (a : S → ℕ) :
    (word T a factor).natDegree ≤ ∑ w ∈ T, a w := by
  classical
  unfold word
  refine (Polynomial.natDegree_prod_le T (fun w => factor w ^ a w)).trans ?_
  apply Finset.sum_le_sum
  intro w _
  refine (Polynomial.natDegree_pow_le_of_le (a w) (m := 1) ?_).trans ?_
  · cases w using OnePoint.rec with
    | infty => simp [factor]
    | coe w => simp [factor]
  · simp

theorem actual_finite_chart_degree (u : S → ℕ) (fin : (marks u).Finite)
    (pos : ∀ z, 0 < u z) (N : ℕ) (dv : ∀ z, u z ∣ N) (flatChi : orbChi u fin = 0) :
    (word fin.toFinset (debit N u) factor).natDegree ≤ 2*N :=
  (finite_word_degree_le fin.toFinset (debit N u)).trans
    (exact_degree_from_euler u fin pos N dv flatChi).le

#print axioms finite_word_degree_le
#print axioms actual_finite_chart_degree
end
end KiwiLean.R405.FlatDifferential
