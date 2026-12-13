import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A single shifted induction replaces the separate induction on two
exponents. At most one extra unit is charged per occupied hyperplane. -/
namespace KiwiLean.P9a
noncomputable section

variable {j K T : ℝ}

private theorem layer_fraction (hj : 5 ≤ j) (hK : 2 ^ j ≤ K)
    (ht : T ≤ (11/10 : ℝ) ^ j * K ^ (1 / j)) : T ≤ K / 4 := by
  have hj' : 0 < j := by linarith
  have hk : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hb : (11/20 : ℝ) ^ j ≤ 1 / 8 := by
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hj).trans ?_
    norm_num
  have hc : (11/10 : ℝ) ^ j ≤ 2 ^ j / 8 := by
    rw [show (11/20 : ℝ) = (11/10)/2 by norm_num,
      Real.div_rpow (by norm_num) (by norm_num), div_le_iff₀ (by positivity)] at hb
    linarith
  have hx : 2 ^ j / 2 ≤ K ^ (1 - 1/j) := by
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ)^j) hK
      (show 0 ≤ 1 - 1/j from sub_nonneg.mpr ((div_le_iff₀ hj').mpr (by linarith)))
    rw [← Real.rpow_mul (by norm_num), show j * (1 - 1/j) = j - 1 by field_simp,
      Real.rpow_sub (by norm_num), Real.rpow_one] at hh
    exact hh
  calc
    T ≤ K ^ (1 - 1/j) / 4 * K ^ (1/j) := ht.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = K / 4 := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hk, sub_add_cancel, Real.rpow_one]

private theorem excess_power (hj : 5 ≤ j) (hk : 0 < K)
    (hK : K ^ (2 / (j + 1)) ≤ 2 ^ (j + 1)) :
    K ^ (2/j^2) * K ^ (1 - 2/j) ≤ (5/4) * K ^ (1 - 2/(j+1)) := by
  have hj' : 0 < j := by linarith
  have he : (j + 1) * (1 / j^2) ≤ 1/4 := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hb : (2 : ℝ) ^ (1/4 : ℝ) ≤ 5/4 := by
    have he' : (2 : ℝ) ≤ (5/4 : ℝ) ^ (4 : ℝ) := by norm_num
    have h := Real.rpow_le_rpow (by norm_num) he' (by norm_num : (0 : ℝ) ≤ 1/4)
    rw [← Real.rpow_mul (by norm_num), show (4 : ℝ)*(1/4) = 1 by norm_num,
      Real.rpow_one] at h
    exact h
  have hc := Real.rpow_le_rpow (by positivity) hK (show 0 ≤ 1/j^2 by positivity)
  rw [← Real.rpow_mul hk.le, ← Real.rpow_mul (by norm_num)] at hc
  rw [← Real.rpow_add hk,
    show 2/j^2 + (1 - 2/j) = 2/(j+1) * (1/j^2) + (1 - 2/(j+1)) by field_simp; ring,
    Real.rpow_add hk]
  exact mul_le_mul_of_nonneg_right
    (hc.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) he).trans hb)) (by positivity)

/-- The slice budget fits the factor two available in dimension induction.
For the Helly application K is one plus the number of nonvertex lattice points. -/
theorem shifted_cost (hj : 5 ≤ j) (hK : 2 ^ j ≤ K)
    (hbig : K ^ (2 / (j + 1)) ≤ 2 ^ (j + 1)) (hT : 0 ≤ T)
    (ht : T ≤ (11/10 : ℝ) ^ j * K ^ (1 / j)) :
    T ^ (2/j) * (K + T) ^ (1 - 2/j) ≤ 2 * K ^ (1 - 2/(j+1)) := by
  have hj' : 0 < j := by linarith
  have hk : 0 < K := lt_of_lt_of_le (by positivity) hK
  have ha : 0 ≤ 1 - 2/j := sub_nonneg.mpr ((div_le_iff₀ hj').mpr (by linarith))
  have hr : T ^ (2/j) ≤ (11/10 : ℝ)^2 * K ^ (2/j^2) := by
    have h := Real.rpow_le_rpow hT ht (show 0 ≤ 2/j by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul hk.le, show j * (2/j) = 2 by field_simp,
      show 1/j * (2/j) = 2/j^2 by field_simp] at h
    norm_num at h ⊢
    exact h
  have hs : (K + T) ^ (1 - 2/j) ≤ (5/4 : ℝ) * K ^ (1 - 2/j) := by
    have hf := layer_fraction hj hK ht
    refine (Real.rpow_le_rpow (by positivity) (show K + T ≤ 5/4*K by linarith) ha).trans ?_
    rw [Real.mul_rpow (by norm_num) hk.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show 1 - 2/j ≤ 1 by linarith [show 0 ≤ 2/j by positivity])).trans_eq (Real.rpow_one _)
  have he := excess_power hj hk hbig
  refine (mul_le_mul hr hs (by positivity) (by positivity)).trans ?_
  linarith only [he, show 0 ≤ K ^ (1 - 2/(j+1)) by positivity]

#print axioms shifted_cost
end
end KiwiLean.P9a
