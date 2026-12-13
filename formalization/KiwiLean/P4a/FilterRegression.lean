import KiwiLean.P4a.FilteredModes

/-! Exact summability and regression variance for each of the two filtered coordinates. -/
namespace KiwiLean.P4a
noncomputable section

def modeVar (H a w : ℝ) (n : ℕ) :=
  (amplitude H a w n)^2 / (a * (a + rate H n))

def regression (H a w : ℝ) (n : ℕ) :=
  amplitude H a w n / (a + rate H n)

variable {H a l w : ℝ}

theorem filterCov_zero (ha : 0 < a) (hl : a < l) :
    filterCov a l 0 = 1/(a*(a+l)) := by
  have hp := ha.trans hl
  have hg : 0 < l^2 - a^2 := by nlinarith
  simp only [filterCov,mul_zero,Real.exp_zero,mul_one]
  field_simp
  ring

theorem part_zero (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1) (w : ℝ) (n : ℕ) :
    part H a w 0 n = modeVar H a w n := by
  rw [part,filterCov_zero ha (ha'.trans_lt (rate_gt_one h₁ n)),modeVar,mul_one_div]

theorem modeVar_sum (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) :
    HasSum (modeVar H a w) (w - (a*w/balance H)*(H-1/2)) := by
  have hp : 0 < H := by linarith
  have hh := part_sum h₀ h₁ ha ha' hw (le_refl 0)
  rw [show part H a w 0 = modeVar H a w from funext (part_zero h₁ ha ha' w),
    mul_zero,Real.exp_zero,mul_one,slow,corr_zero hp] at hh
  simp only [mul_zero,Real.exp_zero,mul_one,show (1:ℝ)/2+H-1 = H-1/2 by ring] at hh
  exact hh

theorem filtered_unit_variance (h₀ : 1/2 < H) (h₁ : H < 1) :
    HasSum (fun n ↦ modeVar H H (1/2) n + modeVar H (1-H) H n) 1 := by
  have hp : 0 < H := by linarith
  simpa only [part_zero h₁ hp h₁.le,part_zero h₁ (sub_pos.mpr h₁) (by linarith),
    corr_zero hp] using filtered_series h₀ h₁ (le_refl 0)

theorem residual_mode (h₁ : H < 1) (ha : 0 < a) (w : ℝ) (n : ℕ) :
    modeVar H a w n - (regression H a w n)^2 =
      (amplitude H a w n)^2 * rate H n / (a * (a + rate H n)^2) := by
  have hp := zero_lt_one.trans (rate_gt_one h₁ n)
  unfold modeVar regression
  field_simp
  ring

theorem regression_lt (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) (n : ℕ) : (regression H a w n)^2 < modeVar H a w n := by
  have hp := zero_lt_one.trans (rate_gt_one h₁ n)
  have hb := amplitude_pos h₀ h₁ ha ha' hw n
  rw [← sub_pos,residual_mode h₁ ha]
  positivity

theorem regression_ell2 (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) : Summable (fun n ↦ (regression H a w n)^2) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ (regression_lt h₀ h₁ ha ha' hw n).le)
    (modeVar_sum h₀ h₁ ha ha' hw).summable

theorem residual_positive (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) :
    0 < (∑' n, modeVar H a w n) - ∑' n, (regression H a w n)^2 := by
  have he := regression_lt h₀ h₁ ha ha' hw
  exact sub_pos.mpr (Summable.tsum_lt_tsum (i := 0) (fun n ↦ (he n).le) (he 0)
    (regression_ell2 h₀ h₁ ha ha' hw) (modeVar_sum h₀ h₁ ha ha' hw).summable)

#print axioms filtered_unit_variance
#print axioms modeVar_sum
#print axioms residual_positive
end
end KiwiLean.P4a
