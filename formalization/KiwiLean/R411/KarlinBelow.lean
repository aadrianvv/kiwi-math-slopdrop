import KiwiLean.R411.GridTransfer
import KiwiLean.R411.GridData
import KiwiLean.R411.KarlinSixteen

/-! # Karlin's endpoint conjecture at and below the Chebyshev cap -/
namespace KiwiLean.R411
open Set RationalJets
variable {n k : ℕ} {τ : ℝ}

theorem karlin_below (hk : 1 ≤ k) (hr : k < n) (hl : 0 ≤ τ) (hu : τ ≤ Spline.sigma n) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  by_cases hn : n ≤ 16
  · exact karlin_sixteen hn hk hr hl
  by_cases h : 100 ≤ n ∨ n ≤ k+3
  · exact karlin_covered hk hr h hl
  obtain ⟨t,ht⟩ := verified (by omega : 17 ≤ n) (by omega) k hk (by omega)
  exact karlin_grid (by omega) ht hl hu

#print axioms karlin_below
end KiwiLean.R411
