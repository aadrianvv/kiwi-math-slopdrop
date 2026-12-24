import KiwiLean.P4a.BlockLimit
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Shift the first block arbitrarily, with bounds uniform in the start. -/
namespace KiwiLean.P4a.BlockProduct

open Finset
open scoped BigOperators
noncomputable section

variable {S : Type*} [NormedRing S] [CompleteSpace S]

theorem projectedLimit_factor (A P : S) (E : ℕ → S) {M D a : ℝ} (hM : 0 ≤ M)
    (ha : 0 ≤ a) (ha' : a < 1)
    (hU : ∀ j, ‖product (fun k => A + E k) j‖ ≤ M)
    (hE : ∀ j : ℕ, ‖E j‖ ≤ D * a^j) :
    projectedLimit A P E = (1 + ∑' j, product (fun k => A + E k) j * E j) * P := by
  let f : ℕ → S := fun j => product (fun k => A + E k) j * E j
  have hs : Summable f := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one ha ha').mul_left (M * D)) (fun j => by
      exact (norm_mul_le _ _).trans ((mul_le_mul (hU j) (hE j) (norm_nonneg _) hM).trans_eq
        (mul_assoc _ _ _).symm))
  rw [projectedLimit, add_mul, one_mul]
  exact congrArg (P + ·) (hs.tsum_mul_right P)

omit [CompleteSpace S] in
theorem shifted_uniform (A : S) (E : ℕ → S) {C D a : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 ≤ a) (ha' : a < 1)
    (hA : ∀ n : ℕ, ‖A^n‖ ≤ C) (hE : ∀ j : ℕ, ‖E j‖ ≤ D * a^j)
    (r : ℕ) (n : ℕ) :
    ‖product (fun j => A + E (r+j)) n‖ ≤ C * Real.exp (C * (D * (1-a)⁻¹)) := by
  apply uniform_product_bound_exp A (fun j => E (r+j)) hC hA _ n
  intro m
  have hsum : ∑ j ∈ range m, a^j ≤ (1-a)⁻¹ := by
    rw [← tsum_geometric_of_lt_one ha ha']
    exact Summable.sum_le_tsum (range m) (fun j _ => pow_nonneg ha j)
      (summable_geometric_of_lt_one ha ha')
  calc
    (∑ j ∈ range m, ‖E (r+j)‖) ≤ ∑ j ∈ range m, D * a^j := by
      apply sum_le_sum
      intro j _
      refine (hE _).trans (mul_le_mul_of_nonneg_left ?_ hD)
      rw [pow_add]
      exact mul_le_of_le_one_left (pow_nonneg ha j) (pow_le_one₀ ha ha'.le)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum hD

theorem shifted_limit_close (A P : S) (E : ℕ → S) {C D a : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 ≤ a) (ha' : a < 1)
    (hA : ∀ n : ℕ, ‖A^n‖ ≤ C) (hE : ∀ j : ℕ, ‖E j‖ ≤ D * a^j)
    (r : ℕ) :
    ‖projectedLimit A P (fun j => E (r+j)) - P‖ ≤
      (C * Real.exp (C * (D * (1-a)⁻¹)) * D * ‖P‖ * (1-a)⁻¹) * a^r := by
  have ht := norm_projectedLimit_sub_sum A P (fun j => E (r+j)) (by positivity)
    (mul_nonneg hD (pow_nonneg ha r)) ha ha'
    (shifted_uniform A E hC hD ha ha' hA hE r)
    (fun j => (hE (r+j)).trans_eq (by rw [pow_add, mul_assoc])) 0
  simpa only [projectedSum, range_zero, sum_empty, add_zero, pow_zero, mul_one, one_mul,
    mul_assoc, mul_comm, mul_left_comm] using ht

end
end KiwiLean.P4a.BlockProduct

#print axioms KiwiLean.P4a.BlockProduct.projectedLimit_factor
#print axioms KiwiLean.P4a.BlockProduct.shifted_uniform
#print axioms KiwiLean.P4a.BlockProduct.shifted_limit_close
