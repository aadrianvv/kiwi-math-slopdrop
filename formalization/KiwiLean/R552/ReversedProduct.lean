import KiwiLean.R552.ResidualCell
import KiwiLean.R552.RectangularBlocks
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Exact coefficient of one exposure pattern

Reflect the generating polynomial around the ambient matching capacity.
The monomial accounting for the prescribed edges becomes the minimum
defect shift. Each remaining factor counts vacancies on its smaller side.
-/

set_option autoImplicit false
noncomputable section
open Finset Polynomial
namespace KiwiLean.R552.Profile

variable {q r : ℕ}

lemma Cell.reflected {c : Cell} (h : Near c.graph r) (j : ℕ) :
    (reflect c.size c.poly).coeff j = c.count j := by
  rw [coeff_reflect,Cell.count,Near.count,Fintype.card_fin]
  by_cases hj : j ≤ c.size
  · rw [revAt_le hj,ite_eq_left hj,Cell.poly,coeff_matchingPolynomial]
  · have hl := Nat.lt_of_not_ge hj
    rw [revAt_eq_self_of_lt hl,ite_eq_right hj]
    exact coeff_eq_zero_of_natDegree_lt ((Cell.degree h).trans_lt hl)

variable {C : Fin q → Cell} (h : ∀ i, Near (C i).graph r)
include h

private lemma product_degree (T : Finset (Fin q)) :
    (∏ i ∈ T, (C i).poly).natDegree ≤ ∑ i ∈ T, (C i).size :=
  (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => Cell.degree (h i))

private lemma reflect_product (T : Finset (Fin q)) :
    reflect (∑ i ∈ T, (C i).size) (∏ i ∈ T, (C i).poly) =
      ∏ i ∈ T, reflect (C i).size (C i).poly := by
  induction T using Finset.induction_on with
  | empty => simp [reflect_one]
  | @insert i T hi ih =>
    rw [sum_insert hi,prod_insert hi,prod_insert hi,
      reflect_mul _ _ (Cell.degree (h i)) (product_degree h _),ih]

def contribution (C : Fin q → Cell) (shift b : ℕ) : ℕ :=
  if shift ≤ b then
    ∑ j ∈ piAntidiag univ (b-shift), ∏ i, (C i).count (j i)
  else 0

theorem contribution_coeff {u shift N b : ℕ}
    (hu : u + shift + (∑ i, (C i).size) = N) (hb : b ≤ N) :
    ((X : ℕ[X])^u * ∏ i, (C i).poly).coeff (N-b) = contribution C shift b := by
  have hx : ((X : ℕ[X])^u).natDegree ≤ u + shift := by rw [natDegree_X_pow]; omega
  rw [← revAt_le hb,← coeff_reflect,← hu,reflect_mul _ _ hx (product_degree h _),
    reflect_monomial,reflect_product h,revAt_le (Nat.le_add_right u shift),Nat.add_sub_cancel_left,
    coeff_X_pow_mul',contribution,Sparse.coeff_product]
  simp_rw [fun i => Cell.reflected (h i)]

#print axioms contribution_coeff
end KiwiLean.R552.Profile
