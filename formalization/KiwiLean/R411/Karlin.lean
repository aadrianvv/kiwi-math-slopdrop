import KiwiLean.R411.KarlinBelow
import KiwiLean.R411.HighDominance
import KiwiLean.R411.IntervalData
import KiwiLean.R411.ScoreWitness

/-! # Karlin's endpoint conjecture

We use real Cⁿ⁻¹ representatives. On the interval their values have
magnitude at most one, and their (n−1)-st derivative is τ-Lipschitz.
The supremum of the k-th derivative magnitude attains its maximum at
both endpoints, for every 1 ≤ k < n and every nonnegative cap τ.
-/
namespace KiwiLean.R411
open Set

theorem karlin {n k : ℕ} {τ : ℝ} (hk : 1 ≤ k) (hr : k < n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  rcases le_total τ (Spline.sigma n) with h|h
  · exact karlin_below hk hr hτ h
  by_cases hn : n ≤ 16
  · exact karlin_sixteen hn hk hr hτ
  by_cases ht : 100 ≤ n ∨ n ≤ k+3
  · exact karlin_covered hk hr ht hτ
  have hl : 17 ≤ n := by omega
  have hu : n < 100 := by omega
  have hv : k+4 ≤ n := by omega
  obtain ⟨s,hs,he⟩ := stretch_exists (by omega) h
  apply karlin_of_dominates hr hs he
  exact HighTable.endpoint hl hu hk hv (by linarith) (HighTable.verified hl hu)
    (HighTable.witness hl hu hk hv)

#print axioms karlin
end KiwiLean.R411
