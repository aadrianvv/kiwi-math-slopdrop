import KiwiLean.R552.RectangularBlocks
import KiwiLean.R552.DeletionBalance

/-!
# Completion counts after equal deletions on the two sides

A balanced deletion vector embeds the residual degree compositions in
the original ones by adding the vector to the completion sizes. The
falling-factorial cost is charged individually at each site.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Nat
namespace KiwiLean.R552.Sparse

private lemma shift_choose {d a : ℕ} (ha : a ≤ d) (k : ℕ) :
    (d-a).choose k ≤ d.choose (k+a) := by
  by_cases hk : k ≤ d-a
  · have h : k+a ≤ d := by omega
    rw [← Nat.choose_symm hk,← Nat.choose_symm h,show d-(k+a)=d-a-k by omega]
    exact Nat.choose_le_choose _ (Nat.sub_le _ _)
  · simp [Nat.choose_eq_zero_of_lt (by omega : d-a < k)]

lemma rect_desc {d a : ℕ} (ha : a ≤ d) (k : ℕ) :
    rect d a a k * d.descFactorial a ≤ rect d 0 0 (k+a) := by
  have he : (d-a).choose k * k ! * d.descFactorial a =
      d.choose (k+a) * (k+a)! := by
    have hh := Nat.descFactorial_mul_descFactorial (n := d) (Nat.le_add_left a k)
    rw [Nat.add_sub_cancel,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose d (k+a),mul_comm (k !),
      mul_comm ((k+a)!)] at hh
    exact hh
  simp only [rect,Nat.sub_zero]
  rw [mul_assoc, mul_assoc, ← mul_assoc ((d-a).choose k) (k !),he,
    mul_assoc (d.choose (k+a))]
  exact Nat.mul_le_mul_right _ (shift_choose ha k)

lemma balanced_site {d a : ℕ} (hd : 0 < d) (ha : a ≤ d) (k : ℕ) :
    (rect d a a k : ℝ) ≤ (Real.exp 1 / d)^a * (rect d 0 0 (k+a) : ℝ) := by
  rw [show Real.exp 1 / d = ((d : ℝ) / Real.exp 1)⁻¹ from (inv_div _ _).symm,
    inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (descending_bound hd ha) (Nat.cast_nonneg _)).trans
    (by exact_mod_cast rect_desc ha k)

variable {q d h : ℕ}

lemma balanced_product (hd : 0 < d) {a : Fin q → ℕ} (ha : ∀ i, a i ≤ d)
    (hs : ∑ i, a i = h) (j : Fin q → ℕ) :
    (∏ i, (rect d (a i) (a i) (j i) : ℝ)) ≤
      (Real.exp 1 / d)^h * ∏ i, (rect d 0 0 ((j+a) i) : ℝ) := by
  have he := prod_le_prod₀ (s := univ) (fun i _ => Nat.cast_nonneg _)
    (fun i _ => balanced_site hd (ha i) (j i))
  rwa [prod_mul_distrib,prod_pow_eq_pow_sum,hs] at he

theorem balanced_insertions (hd : 0 < d) {a : Fin q → ℕ} (ha : ∀ i, a i ≤ d)
    (hs : ∑ i, a i = h) (k : ℕ) :
    (completions d a a k : ℝ) ≤
      (Real.exp 1 / d)^h * (matchingCount (blockGraph q d) (k+h) : ℝ) := by
  have hm : (piAntidiag univ k).map (addRightEmbedding a) ⊆ piAntidiag univ (k+h) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    simp [sum_add_distrib, (mem_piAntidiag.mp hj).1, hs]
  rw [← completions_zero,completions,completions,Nat.cast_sum,Nat.cast_sum]
  simp only [Nat.cast_prod, Pi.zero_apply]
  refine le_trans (sum_le_sum (fun j _ => balanced_product hd ha hs j)) ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := sum_le_sum_of_subset_of_nonneg
    (f := fun j => ∏ i, (rect d 0 0 (j i) : ℝ)) hm (fun _ _ _ => by positivity)
  simpa only [sum_map,addRightEmbedding_apply] using he

#print axioms balanced_insertions
end KiwiLean.R552.Sparse
