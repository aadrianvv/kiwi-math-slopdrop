import KiwiLean.R411.PolynomialCap
import KiwiLean.R411.KarlinLow

/-! # The low-order endpoint comparison at every nonnegative cap -/

namespace KiwiLean.R411
open Spline Set

theorem karlin_low_all {n k : ℕ} {τ : ℝ} (hn : 256 ≤ n) (hk : 3 ≤ k) (hu : k ≤ 37)
    (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  rcases le_total (sigma n) τ with h|h
  · exact karlin_low hn hk hu h
  apply karlin_of_prev (by omega) hτ h
  intro F d hF hd hz
  have hs := stationary_low hn hk hu (by norm_num : (2:ℝ) ≤ 2) hd.1
    (by linarith [hd.2]) (hF.mono h) hz
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hu' : (k:ℝ) ≤ 37 := by exact_mod_cast hu
  have hD : 0 < D n k := by unfold D; positivity
  apply (div_le_div_iff_of_pos_right hD).mp
  rw [prev_ratio (by omega) (by omega)]
  refine hs.trans (le_trans (b := 1/2) ?_ ?_)
  · push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [div_le_div_iff₀ (by norm_num) (by have : 0 < (n:ℝ)-1 := (by linarith); positivity)]
  nlinarith

#print axioms karlin_low_all
end KiwiLean.R411
