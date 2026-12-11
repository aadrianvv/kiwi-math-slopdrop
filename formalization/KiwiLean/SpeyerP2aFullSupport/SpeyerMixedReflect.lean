module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedLocalPolynomial
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid Polynomial
open scoped BigOperators Classical Polynomial

theorem reflect_X_add_C (z : ℝ) : reflect 1 (X+C z) = 1+C z*X := by
  rw [reflect_add,reflect_C]
  have H : reflect 1 (X:ℝ[X]) = 1 := by
    simpa only [pow_one, revAt_le (show 1≤1 by omega),Nat.sub_self,pow_zero] using reflect_monomial (R:=ℝ) 1 1
  rw [H,pow_one]

theorem reflect_prod_X_add_C {I : Type*} (S : Finset I) (z : I → ℝ) :
    reflect S.card (∏ i∈S, (X+C (z i))) = ∏ i∈S, (1+C (z i)*X) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.card_insert_of_notMem hj,Finset.prod_insert hj,Finset.prod_insert hj]
    have h₁ : (X + C (z j)).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (by simp)
    have h₂ : (∏ i∈S, (X+C (z i))).natDegree ≤ S.card := by
      refine (natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ i∈S, 1 := Finset.sum_le_sum (fun i _ =>
          natDegree_add_le_of_degree_le (by simp) (by simp))
        _ = _ := by simp
    rw [add_comm S.card 1,reflect_mul _ _ h₁ h₂,reflect_X_add_C,ih]

theorem reflect_finset_sum {I : Type*} (S : Finset I) (F : I → ℝ[X]) (k : ℕ) :
    reflect k (∑ i∈S, F i) = ∑ i∈S, reflect k (F i) := by
  apply Polynomial.ext
  intro j
  simp [coeff_reflect,finsetSum_coeff]

#print axioms reflect_prod_X_add_C
end KiwiLean.Speyer.Structure.Cells
