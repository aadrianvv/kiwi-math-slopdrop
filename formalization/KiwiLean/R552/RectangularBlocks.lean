import KiwiLean.R552.BlockUnion
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Rectangular block coefficients after arbitrary endpoint removals
-/

set_option autoImplicit false
noncomputable section
open Finset Polynomial SimpleGraph
open scoped Nat
namespace KiwiLean.R552.Sparse

/-- The antidiagonal coefficient formula, without a common degree bound
on the factors. -/
theorem coeff_product {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → ℕ[X]) (k : ℕ) :
    (∏ i, P i).coeff k = ∑ j ∈ piAntidiag univ k, ∏ i, (P i).coeff (j i) := by
  let N := k + ∑ i, (P i).natDegree
  have hp (i) : (P i).natDegree < N+1 := by
    apply Nat.lt_succ_of_le
    exact (single_le_sum (f := fun i => (P i).natDegree)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ _)
  have he : (∏ i, P i) =
      ∏ i, ∑ j ∈ range (N+1), C ((P i).coeff j) * X^j := by
    exact prod_congr rfl fun i _ => (P i).as_sum_range_C_mul_X_pow' (hp i)
  rw [he,prod_univ_sum,finsetSum_coeff]
  simp only [prod_mul_distrib,← map_prod,prod_pow_eq_pow_sum]
  simp only [C_mul_X_pow_eq_monomial,
    coeff_monomial]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_filter,Fintype.mem_piFinset,mem_range,mem_piAntidiag,mem_univ,
    implies_true,and_true]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_,h⟩⟩
  apply Nat.lt_succ_of_le
  have hj : j i ≤ ∑ t, j t := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  exact (hj.trans_eq h).trans (Nat.le_add_right _ _)

def rect (d a b k : ℕ) : ℕ := (d-a).choose k * (d-b).choose k * k !

variable {q : ℕ}

def completions (d : ℕ) (a b : Fin q → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ piAntidiag univ k, ∏ i, rect d (a i) (b i) (j i)

def factors (d : ℕ) (a b : Fin q → ℕ) (i : Fin q) : ℕ[X] :=
  matchingPolynomial (completeBipartiteGraph (Fin (d-a i)) (Fin (d-b i)))

theorem completions_eq_coeff (d : ℕ) (a b : Fin q → ℕ) (k : ℕ) :
    completions d a b k = (∏ i, factors d a b i).coeff k := by
  rw [coeff_product]
  simp [completions,factors,coeff_matchingPolynomial,matchingCount_completeBipartite,rect]

theorem completions_zero (q d k : ℕ) :
    completions d (0 : Fin q → ℕ) 0 k = matchingCount (blockGraph q d) k := by
  rw [completions_eq_coeff, matchingCount_blockGraph]
  simp [factors]

#print axioms completions_eq_coeff
#print axioms completions_zero
end KiwiLean.R552.Sparse
