module

public import KiwiLean.P5a.UpperDyadic

/-! # Summing the additive sparse terms without exceptional groups

The same group-size estimate (11) controls the square root of the
description length and its first power. The two logarithms can be
absorbed with exponents 1/8, leaving geometric decay 2^(-j/4).
There is no cutoff of the large-imbalance tail in these sums. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset

variable {p A C : ℝ} {n : ℕ}

noncomputable def entropyRoot (A p : ℝ) :=
  √p * (1 + log (1/p)) * √(1 + log A)

theorem entropyRoot_sq (hA : 1 ≤ A) (hp : 0 ≤ p) :
    (entropyRoot A p)^2 = p * (1 + log (1/p))^2 * (1 + log A) := by
  rw [entropyRoot, mul_pow, mul_pow, sq_sqrt hp, sq_sqrt (by linarith [log_nonneg hA])]

theorem entropyRoot_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) : 0 ≤ entropyRoot A p := by
  rcases hp.eq_or_lt with h | h
  · simp [entropyRoot,← h]
  have hl := log_nonneg ((one_le_div h).mpr hp')
  unfold entropyRoot
  positivity

private theorem entropy_p (hp : 0 ≤ p) :
    √p * (1 + log (1/p)) ≤ 8 * p^(3/8:ℝ) := by
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  have h₁ := log_le_sub_one_of_pos (rpow_pos_of_pos h (-1 / 8))
  rw [log_rpow h] at h₁
  have h₂ : √p * p^(-1/8:ℝ) = p^(3/8:ℝ) := by
    rw [sqrt_eq_rpow,← rpow_add h]
    norm_num
  rw [one_div,log_inv]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg p),sqrt_nonneg p]

private theorem entropy_A (hA : 1 ≤ A) :
    √(1 + log A) ≤ 2 * A^(1/8:ℝ) := by
  have ha := zero_lt_one.trans_le hA
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos ha (1/4))
  rw [log_rpow ha] at h
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,← rpow_mul_natCast ha.le,show (1/8:ℝ) * ↑(2:ℕ) = 1/4 by norm_num]
  linarith only [h]

private theorem entropy_term (j : ℕ) (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hsize : p ≤ C * A^(1/3:ℝ) * ((2:ℝ)^j)^(-2/3:ℝ)) :
    entropyRoot A p ≤ 16 * C^(3/8:ℝ) * A^(1/4:ℝ) * ((2:ℝ)^(-1/4:ℝ))^j := by
  have ha := zero_lt_one.trans_le hA
  have hc := (entropy_p hp).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hp hsize (by norm_num : (0:ℝ) ≤ 3/8)) (by norm_num))
  refine (mul_le_mul hc (entropy_A hA) (sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hC (by positivity),
    ← rpow_mul ha.le,← rpow_mul (by positivity : 0 ≤ (2:ℝ)^j),
    show (1/3:ℝ)*(3/8) = 1/8 by norm_num,show (-2/3:ℝ)*(3/8) = -1/4 by norm_num]
  have h₁ : A^(1/8:ℝ) * A^(1/8:ℝ) = A^(1/4:ℝ) := by
    rw [← rpow_add ha]
    norm_num
  have h₂ : ((2:ℝ)^j)^(-1/4:ℝ) = ((2:ℝ)^(-1/4:ℝ))^j := by
    rw [← rpow_natCast_mul (by norm_num),← rpow_mul_natCast (by norm_num)]
    congr 1
    ring
  rw [h₂,← h₁]
  ring

noncomputable def entropyConstant (C : ℝ) :=
  16 * C^(3/8:ℝ) / (1 - (2:ℝ)^(-1/4:ℝ))

theorem entropyConstant_nonneg (hC : 0 ≤ C) : 0 ≤ entropyConstant C :=
  div_nonneg (by positivity)
    (sub_nonneg.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le)

theorem entropy_sums {p : ℕ → ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hp : ∀ j < n, 0 ≤ p j) (hp' : ∀ j < n, p j ≤ 1)
    (hsize : ∀ j < n, p j ≤ C * A^(1/3:ℝ) * ((2:ℝ)^j)^(-2/3:ℝ)) :
    (∑ j ∈ range n, entropyRoot A (p j)) ≤ entropyConstant C * √A ∧
    (∑ j ∈ range n, (entropyRoot A (p j))^2) ≤ (entropyConstant C)^2 * √A := by
  let r := (2:ℝ)^(-1/4:ℝ)
  have hr : r < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hg : (∑ i ∈ range n, r^i) ≤ 1 / (1-r) := by
    rw [geom_sum_eq hr.ne,← neg_div_neg_eq (r^n - 1),neg_sub,neg_sub,
      div_le_div_iff_of_pos_right (sub_pos.mpr hr)]
    exact sub_le_self _ (by unfold r; positivity)
  have hE := entropyConstant_nonneg hC
  have he (j) (hj : j ∈ range n) := entropyRoot_nonneg (A := A)
    (hp j (mem_range.mp hj)) (hp' j (mem_range.mp hj))
  have hs : (∑ j ∈ range n, entropyRoot A (p j)) ≤ entropyConstant C * A^(1/4:ℝ) := by
    refine (sum_le_sum (s := range n) fun i hi =>
      entropy_term i hA hC (hp i (mem_range.mp hi)) (hsize i (mem_range.mp hi))).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq ?_
    unfold r entropyConstant
    ring
  refine ⟨hs.trans (mul_le_mul_of_nonneg_left ?_ hE),?_⟩
  · rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hA (by norm_num)
  · let T := ∑ j ∈ range n, entropyRoot A (p j)
    have hsq : (∑ j ∈ range n, (entropyRoot A (p j))^2) ≤ T^2 := by
      rw [sq T]
      unfold T
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [sq]
      exact mul_le_mul_of_nonneg_right (single_le_sum he hi) (he i hi)
    refine hsq.trans ((pow_le_pow_left₀ (sum_nonneg he) hs 2).trans_eq ?_)
    rw [mul_pow,← rpow_mul_natCast (zero_le_one.trans hA),sqrt_eq_rpow]
    norm_num

end KiwiLean.P5a.SparseReplay
