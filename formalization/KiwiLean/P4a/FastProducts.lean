import KiwiLean.P4a.SchurBudget
import Mathlib.Analysis.SpecificLimits.Normed

/-! Uniform lower bounds for every finite principal minor of the diagonal
fast innovation covariance, for each fixed positive time. -/
namespace KiwiLean.P4a
open Finset Real
noncomputable section

variable {H t q x : ℝ}

theorem fast_summable (H : ℝ) (ht : 0 < t) : Summable (fastDiag H t) := by
  have hh := summable_geometric_of_lt_one (exp_pos (-t)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hs := (summable_nat_add_iff 2).mpr hh
  unfold fastDiag
  simp_rw [fast_exp]
  exact hs.mul_left (exp (H*t))

theorem fast_square (h₁ : H < 1) (ht : 0 < t) :
    Summable (fun n ↦ (fastDiag H t n)^2) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) _ (fast_summable H ht)
  intro n
  exact pow_le_of_le_one (exp_pos _).le
    (decay_lt_one (zero_lt_one.trans (rate_gt_one h₁ n)) ht).le two_ne_zero

private theorem factor_bound (hx : 0 ≤ x) (h : x ≤ q) (hq : q < 1) :
    exp (-(x/(1-q))) ≤ 1 - x := by
  have h₁ := sub_pos.mpr hq
  have h₂ := sub_pos.mpr (h.trans_lt hq)
  rw [exp_neg,inv_le_iff_one_le_mul₀' (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) h₂.le)
  field_simp
  nlinarith

theorem finite_product_bound {v : ℕ → ℝ} (hs : Summable v) (hv : ∀ i, 0 ≤ v i)
    (hu : ∀ i, v i ≤ q) (hq : q < 1) (s : Finset ℕ) :
    exp (-((∑' i, v i)/(1-q))) ≤ ∏ i ∈ s, (1 - v i) := by
  calc exp (-((∑' i, v i)/(1-q))) ≤ exp (-((∑ i ∈ s, v i)/(1-q))) := by
         apply exp_le_exp.mpr
         exact neg_le_neg (div_le_div_of_nonneg_right
           (hs.sum_le_tsum s (fun i _ ↦ hv i)) (sub_nonneg.mpr hq.le))
    _ = ∏ i ∈ s, exp (-(v i/(1-q))) := by
          rw [← Real.exp_sum,sum_neg_distrib,← sum_div]
    _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le)
               (fun i _ ↦ factor_bound (hv i) (hu i) hq)

theorem fast_product (h₁ : H < 1) (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : Finset ℕ, c ≤ ∏ n ∈ s, (1 - (fastDiag H t n)^2) := by
  have he (n : ℕ) : (fastDiag H t n)^2 ≤ exp (-t)^2 := by
    have hh := rate_gt_one h₁ n
    exact pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (by nlinarith)) _
  have hx : exp (-t)^2 < 1 := by
    have hh := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    nlinarith [exp_pos (-t)]
  exact ⟨_,exp_pos _,finite_product_bound (fast_square h₁ ht) (fun _ ↦ sq_nonneg _) he hx⟩

#print axioms fast_square
#print axioms fast_product
end
end KiwiLean.P4a
