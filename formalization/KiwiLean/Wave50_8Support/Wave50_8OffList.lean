module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

open Real
namespace KiwiLean.Wave50_8

/-- After the Fomin–Lulov/Stirling input, the cubic degree bound
converts the figure to a single exponent in n. -/
theorem offList_rpow_reduce (n f C a b : ℝ)
    (hn : 1 ≤ n) (hC : 0 ≤ C) (hf : n^3/12 ≤ f)
    (ha0 : a ≤ 0) (ha1 : -1 ≤ a) :
    C * n^(1/2:ℝ) * n^b * f^a ≤ (12*C) * n^(1/2+b+3*a) := by
  have hn0 : 0 < n := by linarith
  have hL : 0 < n^3/12 := by positivity
  have hfP : f^a ≤ (n^3/12)^a := rpow_le_rpow_of_nonpos hL hf ha0
  have hB : (12:ℝ)^(-a) ≤ (12:ℝ) := by
    simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 12 by norm_num)
      (show -a ≤ 1 by linarith)
  have hT : (n^3/12)^a ≤ 12 * n^(3*a) := by
    rw [div_rpow (by positivity) (by norm_num), ← rpow_natCast_mul (n := 3) hn0.le]
    change n^(3*a) / (12:ℝ)^a ≤ 12 * n^(3*a)
    rw [div_eq_mul_inv,← rpow_neg (by norm_num : (0:ℝ) ≤ 12),mul_comm 12]
    exact mul_le_mul_of_nonneg_left hB (rpow_nonneg hn0.le _)
  calc
    _ ≤ C * n^(1/2:ℝ) * n^b * (12 * n^(3*a)) :=
      mul_le_mul_of_nonneg_left (hfP.trans hT) (by positivity)
    _ = _ := by
      rw [rpow_add hn0 (1/2+b) (3*a),rpow_add hn0 (1/2) b]
      ring

/-- The two small divisors are kept separate; all larger divisors
have stronger power decay. No subpolynomial divisor estimate is needed. -/
theorem offList_term_cases (n f C d : ℝ)
    (hn : 1 ≤ n) (hC : 0 ≤ C) (hf : n^3/12 ≤ f)
    (hd : d = 2 ∨ d = 3 ∨ 4 ≤ d) :
    C * n^(1/2:ℝ) * n^(-1/(2*d)) * f^(-(1-1/d)) ≤
      (12*C) * n^(if d < 4 then (-5/4:ℝ) else -7/4) := by
  have hd0 : 0 < d := by rcases hd with h | h | h <;> linarith
  have hdn : 1 ≤ d := by rcases hd with h | h | h <;> linarith
  have H := offList_rpow_reduce n f C (-(1-1/d)) (-1/(2*d)) hn hC hf
    (by have := one_div_le_one_div_of_le (show (0:ℝ) < 1 by norm_num) hdn; simpa using this)
    (by have := one_div_nonneg.mpr hd0.le; linarith)
  refine H.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn ?_) (by positivity))
  rcases hd with rfl | rfl | hd4
  · norm_num
  · norm_num
  · rw [ite_eq_right (not_lt.mpr hd4)]
    have hb : -1/(2*d) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    have ha : 1/d ≤ 1/(4:ℝ) := one_div_le_one_div_of_le (by norm_num) hd4
    linarith

#print axioms offList_term_cases
end KiwiLean.Wave50_8
