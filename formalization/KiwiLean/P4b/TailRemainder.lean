import KiwiLean.P4b.LampertiCovariance
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Quadratic cancellation at long lags in the integrated-fBM covariance.
Both the binomial remainder and its exponent derivative admit elementary
uniform bounds. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

def tailPower (p y : ℝ) : ℝ := (1-y)^p - 1 + p*y
def tailLog (p y : ℝ) : ℝ := (1-y)^p * log (1-y) + y

variable {p y h t m : ℝ}

theorem tail_remainders (hp : 1 ≤ p) (hp' : p ≤ 4) (hy : 0 ≤ y) (hy' : y < 1) :
    tailPower p y ∈ Icc 0 (16*y^2) ∧ tailLog p y ∈ Icc 0 (4*y^2) := by
  have hx := sub_pos.mpr hy'
  have hr := Real.rpow_pos_of_pos hx p
  have hb : 1 - p*y ≤ (1-y)^p := by
    simpa [sub_eq_add_neg] using one_add_mul_self_le_rpow_one_add
      (show -1 ≤ -y by linarith) hp
  have ht : (1-y)^p ≤ 1-y := Real.rpow_le_self_of_le_one hx.le (by linarith) hp
  have hl := Real.log_le_sub_one_of_pos hx
  have hl' : log (1-y) ≤ 0 := by linarith
  have hv : 0 ≤ tailLog p y := by
    unfold tailLog
    linarith only [Real.self_sub_one_le_mul_log hx.le, mul_le_mul_of_nonpos_right ht hl']
  have hv' : tailLog p y ≤ 4*y^2 := by
    unfold tailLog
    linarith only [mul_le_mul_of_nonneg_left hl hr.le, mul_le_mul_of_nonneg_right hb hy,
      mul_le_mul_of_nonneg_right hp' (sq_nonneg y)]
  have he : tailPower p y ≤ p * tailLog p y := by
    have hh := Real.self_sub_one_le_mul_log hr.le
    rw [Real.log_rpow hx] at hh
    unfold tailPower tailLog
    linarith only [hh]
  exact ⟨⟨by unfold tailPower; linarith, he.trans
    ((mul_le_mul hp' hv' hv (by norm_num)).trans_eq (by ring))⟩, hv, hv'⟩

def tailTerm (h p t : ℝ) := mode (1+h) t * tailPower p (mode (-1) t)
def tailVariation (h p t : ℝ) := mode (1+h) t * tailLog p (mode (-1) t)

theorem mode_bound (ht : 0 ≤ t) (hm : m ≤ h) :
    mode (-h) t ≤ mode (-m) t :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hm) ht)

theorem tail_terms (hp : 1 ≤ p) (hp' : p ≤ 4) (ht : 0 < t) (hm : m ≤ 1-h) :
    tailTerm h p t ∈ Icc 0 (16*mode (-m) t) ∧
    tailVariation h p t ∈ Icc 0 (4*mode (-m) t) := by
  obtain ⟨hb, hc⟩ := tail_remainders hp hp' (mode_pos (-1) t).le (mode_lt_one ht)
  have he : mode (1+h) t * mode (-1) t ^ 2 ≤ mode (-m) t := by
    rw [sq, ← mode_sum, ← mode_sum, show 1+h+(-1 + -1) = -(1-h) by ring]
    exact mode_bound ht.le hm
  have ha := (mode_pos (1+h) t).le
  refine ⟨⟨mul_nonneg ha hb.1, (mul_le_mul_of_nonneg_left hb.2 ha).trans ?_⟩,
    mul_nonneg ha hc.1, (mul_le_mul_of_nonneg_left hc.2 ha).trans ?_⟩
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left he (by norm_num)
  rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left he (by norm_num)

theorem R_tail (hh : 0 < h) (t : ℝ) :
    R h t = ((2+2*h)*mode (-h) t - mode (-(1+h)) t + tailTerm h (2+2*h) t)/(2+4*h) := by
  unfold R tailTerm tailPower coeff
  rw [show mode h t = mode (1+h) t * mode (-1) t by
    rw [← mode_sum, show 1+h + -1 = h by ring]]
  field_simp
  ring

#print axioms tail_remainders
#print axioms tail_terms
end
end KiwiLean.P4b
