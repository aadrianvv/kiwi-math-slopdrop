import KiwiLean.R411.KarlinThirdAll
import KiwiLean.R411.KarlinPenultimateAll
import KiwiLean.R411.KarlinSecondLastAll
import KiwiLean.R411.KarlinHundred

/-! # The final three derivative orders and the large-order theorem -/

namespace KiwiLean.R411
open Set
variable {n k : ℕ} {τ : ℝ}

theorem karlin_terminal (hk : 1 ≤ k) (hr : k < n) (ht : n ≤ k+3) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  rcases (show k = n-1 ∨ k = n-2 ∨ k = n-3 by omega) with rfl|rfl|rfl
  · exact karlin_penultimate_all (by omega) hτ
  · exact karlin_second_last_all (by omega) hτ
  exact karlin_third_last_all (by omega) hτ

theorem karlin_covered (hk : 1 ≤ k) (hr : k < n) (range : 100 ≤ n ∨ n ≤ k+3)
    (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  rcases range with h|h
  · exact karlin_hundred h hk hr hτ
  exact karlin_terminal hk hr h hτ

#print axioms karlin_terminal
#print axioms karlin_covered
end KiwiLean.R411
