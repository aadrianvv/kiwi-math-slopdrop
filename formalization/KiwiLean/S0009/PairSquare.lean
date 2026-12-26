import Mathlib.Analysis.PSeries

/-! A telescoping bound on each ordered row of pair probabilities
controls the full second moment over any integer interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Filter Real
open scoped Topology
open Finset

lemma sum_ordered (s : Finset ℕ) {F G : ℕ → ℕ → ℝ}
    (sym : ∀ i j, F i j = F j i) (gd : ∀ i j, 0 ≤ G i j)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → F i j ≤ G i j) :
    (∑ i ∈ s, ∑ j ∈ s, F i j) ≤ 2*(∑ i ∈ s, ∑ j ∈ s, G i j) := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (G i j + G j i) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      rcases le_total i j with q|q
      · exact (h i hi j hj q).trans (le_add_of_nonneg_right (gd _ _))
      rw [sym]
      exact (h j hj i hi q).trans (le_add_of_nonneg_left (gd _ _))
    _ = _ := by
      simp only [sum_add_distrib,two_mul]
      congr 1
      rw [sum_comm]

lemma pair_square {F : ℕ → ℕ → ℝ} {K : ℝ} {p : ℕ → ℝ}
    (sym : ∀ i j, F i j = F j i) (kp : 0 < K) (pp : ∀ i, 0 ≤ p i)
    {G : ℕ → ℕ → ℝ} (low : ∀ i j, 0 ≤ G i j) (high : ∀ i j, G i j ≤ K)
    (anti : ∀ i j, G i (j+1) ≤ G i j)
    (pair : ∀ i j, i ≤ j → F i j ≤ p i * (K * p j + (G i j - G i (j+1))))
    {M N : ℕ} (le : M ≤ N) :
    (∑ i ∈ Ico M N, ∑ j ∈ Ico M N, F i j) ≤
      2 * K * (∑ i ∈ Ico M N, p i) * ((∑ i ∈ Ico M N, p i)+1) := by
  apply (sum_ordered _ sym (G := fun i j => p i * (K*p j + (G i j - G i (j+1))))
    (fun i j => mul_nonneg (pp i) (add_nonneg (mul_nonneg kp.le (pp j))
      (sub_nonneg.mpr (anti i j)))) (fun i _ j _ => pair i j)).trans
  let S := ∑ i ∈ Ico M N, p i
  calc
    _ ≤ 2*(∑ i ∈ Ico M N, p i * (K*S + K)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro i _
      rw [←mul_sum,sum_add_distrib,←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (pp _)
      have T : (∑ j ∈ Ico M N, (G i j - G i (j+1))) = G i M - G i N := by
        have T := sum_Ico_sub (G i) le
        rw [sum_sub_distrib] at T ⊢
        linarith
      rw [T]
      exact add_le_add (le_refl _) (by linarith [high i M,low i N])
    _ = _ := by rw [←sum_mul];unfold S;ring

end KiwiLean.S0009
