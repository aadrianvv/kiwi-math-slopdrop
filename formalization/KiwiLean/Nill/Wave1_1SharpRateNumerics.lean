import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace KiwiLean.Wave1_1

/-- The signed simplex mass formula has an inverse-width deficit.
This is a lower error bound, not merely failure of one upper estimate. -/
theorem simplex_mass_deficit (d : ℕ) (hd : 0 < d) (m : ℝ) (hm : 2 ≤ m) :
    1/m ≤ 1 - ((m-1)^(d+1)+(-1:ℝ)^(d+1)*(m-1))/m^(d+1) := by
  have hm0 : 0 < m := by linarith
  by_cases h : d = 1
  · subst d
    norm_num
    apply le_of_eq
    field_simp
    ring
  · let r := d+1
    have hr : 2 ≤ r := by dsimp [r]; omega
    have hrd : 2 ≤ d := by omega
    let x := 1 - 1/m
    have hx0 : 0 ≤ x := sub_nonneg.mpr ((div_le_one hm0).mpr (by linarith))
    have hx1 : x ≤ 1 := sub_le_self _ (by positivity)
    have hey : (m-1)/m = x := by dsimp [x]; field_simp
    have ff : ((m-1)^r+(-1:ℝ)^r*(m-1))/m^r =
        x^r + (-1:ℝ)^r*((m-1)/m^r) := by rw [add_div,← div_pow,hey,mul_div_assoc]
    have hs : (-1:ℝ)^r ≤ 1 := by
      exact (le_abs_self _).trans_eq (by rw [abs_pow,abs_neg,abs_one,one_pow])
    have hdiv : 0 ≤ (m-1)/m^r := by
      exact div_nonneg (by linarith) (by positivity)
    have htail : (m-1)/m^r ≤ 1/m^2 := by
      calc
        _ ≤ m/m^r := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 1/m^d := by
          dsimp [r]
          rw [pow_succ]
          field_simp
        _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by linarith) hrd)
    have H := add_le_add (pow_le_pow_of_le_one hx0 hx1 hr)
      ((mul_le_mul_of_nonneg_right hs hdiv).trans (by simpa only [one_mul] using htail))
    rw [← ff] at H
    change 1/m ≤ 1-((m-1)^r+(-1:ℝ)^r*(m-1))/m^r
    apply le_sub_comm.mp
    refine H.trans ?_
    dsimp [x]
    have Hm : 2*(1/m)^2 ≤ 1/m := by
      apply (le_div_iff₀ hm0).mpr
      field_simp
      have hM : (2:ℝ) ≤ m := hm
      nlinarith
    rw [← one_div_pow]
    nlinarith

#print axioms simplex_mass_deficit
end KiwiLean.Wave1_1
