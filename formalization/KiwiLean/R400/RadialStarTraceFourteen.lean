import KiwiLean.R400.RadialStarEnergy
import KiwiLean.R400.CyclicMajorant
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Exact separator at the trace-14 width

The finite gap trial has strict energy below the harmonic lift's normalized
flux threshold, at L = log 39. This is a real numerical certificate for the
new trial, not an assumption or a proof of analytic lift/flux compatibility.
-/

set_option autoImplicit false

open scoped BigOperators

namespace KiwiLean.R400.RadialStarEnergy

private theorem exp_upper_lt {x b : ℚ} (hx : |x| ≤ 4) (hb : expUpperRational x < b) :
    Real.exp (x : ℝ) < (b : ℝ) :=
  (expUpperRational_sound hx).trans_lt (by exact_mod_cast hb)

set_option maxRecDepth 2048 in
theorem log_thirtyNine_lower : (183/50 : ℝ) < Real.log 39 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 39)).mpr
  have h := exp_upper_lt (x := 183/50) (b := 39) (by norm_num) (by
    unfold expUpperRational
    decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

private theorem exp_seven_tenths_lower :
    (1 + 7/10 + (7/10)^2/2 + (7/10)^3/6 : ℝ) ≤ Real.exp (7/10) := by
  have h := Real.sum_le_exp_of_nonneg (x := (7/10 : ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  exact h

theorem log_thirtyNine_upper : Real.log 39 < (37/10 : ℝ) := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 39)).mpr
  rw [show (37/10 : ℝ) = (3 : ℕ) * (1 : ℝ) + 7/10 by norm_num, Real.exp_add, Real.exp_nat_mul]
  have early : (27/10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have power : (27/10 : ℝ)^3 ≤ (Real.exp 1)^3 :=
    pow_le_pow_left₀ (by norm_num) early.le _
  calc
    (39 : ℝ) < (27/10)^3 * (1 + 7/10 + (7/10)^2/2 + (7/10)^3/6) := by norm_num
    _ ≤ _ := mul_le_mul power exp_seven_tenths_lower (by norm_num) (by positivity)

set_option maxRecDepth 2048 in
theorem arcosh_seven_lower : (21/8 : ℝ) < Real.arcosh 7 := by
  apply Real.exp_lt_exp.mp
  rw [Real.exp_arcosh (by norm_num : (1 : ℝ) ≤ 7)]
  have expCut : Real.exp (21/8 : ℝ) < 139/10 := by
    have h := exp_upper_lt (x := 21/8) (b := 139/10) (by norm_num) (by
      unfold expUpperRational
      decide +kernel)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  have root : (69/10 : ℝ) < Real.sqrt (7^2 - 1) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  exact expCut.trans (by linarith)

/-- The certified trial-energy cap beats the trace-14 flux threshold. -/
theorem log39_energy_cap_lt_trace14_flux :
    2 * Real.pi / Real.log 39 - (5/44 : ℝ) * (2*Real.pi)^2 / (7*(Real.log 39)^2) <
      2 * Real.arcosh 7 / Real.pi := by
  let L := Real.log 39
  let p := Real.pi
  have Llow : (183/50 : ℝ) ≤ L := log_thirtyNine_lower.le
  have Lhigh : L ≤ (37/10 : ℝ) := log_thirtyNine_upper.le
  have Lpos : 0 < L := lt_of_lt_of_le (by norm_num) Llow
  have plow : (31415/10000 : ℝ) ≤ p := by dsimp [p]; linarith [Real.pi_gt_d4]
  have phigh : p ≤ (31416/10000 : ℝ) := by dsimp [p]; linarith [Real.pi_lt_d4]
  have outer : 2*p/L ≤ 2*(31416/10000 : ℝ)/(183/50) := by
    apply (div_le_div_of_nonneg_right ?_ Lpos.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) Llow)
    exact mul_le_mul_of_nonneg_left phigh (by norm_num)
  have subtraction : (5/44 : ℝ) * (2*(31415/10000 : ℝ))^2 / (7*(37/10 : ℝ)^2) ≤
      (5/44 : ℝ) * (2*p)^2 / (7*L^2) := by
    have base : (2*(31415/10000 : ℝ))^2 ≤ (2*p)^2 :=
      pow_le_pow_left₀ (by norm_num) (mul_le_mul_of_nonneg_left plow (by norm_num)) _
    have den : 7*L^2 ≤ 7*(37/10 : ℝ)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Lpos.le Lhigh _) (by norm_num)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left base (by norm_num)) (by norm_num)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) den)
  have flux : 2*(21/8 : ℝ)/(31416/10000) ≤ 2*Real.arcosh 7/p :=
    (div_le_div_of_nonneg_left (by norm_num) Real.pi_pos phigh).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left arcosh_seven_lower.le (by norm_num)) Real.pi_pos.le)
  have numeric : 2*(31416/10000 : ℝ)/(183/50) -
      (5/44 : ℝ)*(2*(31415/10000 : ℝ))^2/(7*(37/10 : ℝ)^2) <
      2*(21/8 : ℝ)/(31416/10000) := by norm_num
  exact (sub_le_sub outer subtraction).trans_lt (numeric.trans_le flux)

/-- All positive finite angular partitions of the circle into at most seven
gaps have a strict trial energy below the trace-14 flux threshold. -/
theorem total_log39_energy_lt_trace14_flux {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (positive : ∀ i ∈ s, 0 < w i) (angle : ∑ i ∈ s, w i = 2*Real.pi) (count : s.card ≤ 7) :
    (∑ i ∈ s, localEnergy (Real.log 39) (w i)) < 2*Real.arcosh 7/Real.pi :=
  (total_energy_bound s w
    (lt_of_lt_of_le (by norm_num) log_thirtyNine_lower.le) positive angle count).trans_lt
    log39_energy_cap_lt_trace14_flux

end KiwiLean.R400.RadialStarEnergy
