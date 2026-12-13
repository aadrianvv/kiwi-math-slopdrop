import KiwiLean.P4a.BlockProduct
import Mathlib.Analysis.SpecificLimits.Normed

/-! Quantitative convergence for perturbations of an operator with a
rank-one limit. This lemma does not commute any operators. -/
namespace KiwiLean.P4a.BlockProduct

open Finset
open scoped BigOperators

variable {S : Type*} [NormedRing S]

def projectedSum (A P : S) (E : ℕ → S) (n : ℕ) : S :=
  P + ∑ j ∈ range n, product (fun k => A + E k) j * E j * P

theorem product_sub_projectedSum (A P : S) (E : ℕ → S) (n : ℕ) :
    product (fun j => A + E j) n - projectedSum A P E n =
      (A^n-P) + ∑ j ∈ range n, (product (fun k => A + E k) j * E j) * (A^(n-1-j)-P) := by
  rw [expand, projectedSum]
  simp only [mul_sub, sum_sub_distrib]
  abel

theorem norm_sub_projectedSum_le (A P : S) (E : ℕ → S) {M D C a b : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (_hC : 0 ≤ C) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hU : ∀ j, ‖product (fun k => A + E k) j‖ ≤ M)
    (hE : ∀ j : ℕ, ‖E j‖ ≤ D * a^j)
    (hA : ∀ j : ℕ, ‖A^j-P‖ ≤ C * b^j) (n : ℕ) :
    ‖product (fun j => A + E j) n - projectedSum A P E n‖ ≤
      C * b^n + M * D * C * ∑ j ∈ range n, a^j * b^(n-1-j) := by
  rw [product_sub_projectedSum, mul_sum]
  refine (norm_add_le _ _).trans (add_le_add (hA n) ((norm_sum_le _ _).trans ?_))
  apply sum_le_sum
  intro j hj
  calc
    ‖(product (fun k => A + E k) j * E j) * (A^(n-1-j)-P)‖ ≤
        (M * (D * a^j)) * (C * b^(n-1-j)) := by
      exact (norm_mul_le _ _).trans
        (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul (hU j) (hE j) (norm_nonneg _) hM)) (hA _) (norm_nonneg _) (by positivity))
    _ = _ := by ring

end KiwiLean.P4a.BlockProduct

#print axioms KiwiLean.P4a.BlockProduct.product_sub_projectedSum
#print axioms KiwiLean.P4a.BlockProduct.norm_sub_projectedSum_le
