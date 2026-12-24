import KiwiLean.R411.Karlin
import KiwiLean.R411.IntervalJets

/-! # Karlin's theorem with one-sided derivatives on the closed interval -/
namespace KiwiLean.R411
open Set

theorem karlin_interval {n k : ℕ} {τ : ℝ} (hk : 1 ≤ k) (hr : k < n) (hτ : 0 ≤ τ) :
    IsGreatest (intervalPointSup n k τ '' Icc (-1:ℝ) 1) (intervalPointSup n k τ 1) ∧
      intervalPointSup n k τ 1 = intervalPointSup n k τ (-1) := by
  have he : EqOn (intervalPointSup n k τ) (pointSup n k τ) (Icc (-1:ℝ) 1) :=
    fun _ hx => intervalPointSup_eq hr hx
  rw [image_congr he,he (right_mem_Icc.mpr (by norm_num)),he (left_mem_Icc.mpr (by norm_num))]
  exact karlin hk hr hτ

#print axioms karlin_interval
end KiwiLean.R411
