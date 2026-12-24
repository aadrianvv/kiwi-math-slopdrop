import KiwiLean.R411.KarlinHigh
import KiwiLean.R411.KarlinLow

/-! # The complete large-n range of the Karlin endpoint comparison -/

namespace KiwiLean.R411
open Set Spline

theorem karlin_large {n k : ℕ} {τ : ℝ} (hk : 3 ≤ k) (hr : k+4 ≤ n)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (hτ : sigma n ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  rcases le_or_gt k 37 with hu|hu
  · exact karlin_low (by omega) hk hu hτ
  exact karlin_high hu (by omega) range hτ

#print axioms karlin_large
end KiwiLean.R411
