import KiwiLean.R411.ShortNear
import KiwiLean.R411.ShortCentral

/-! # The short range 4 ≤ n−k ≤ 25 -/
namespace KiwiLean.R411
open Set
open Spline (sigma)
variable {n k : ℕ} {τ : ℝ}

theorem short_high (hn : 100 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 25)
    (ht : sigma n ≤ τ) : Karlin n k τ := by
  obtain ⟨s,hs,he⟩ := stretch_exists (by omega) ht
  exact karlin_of_dominates (by omega) hs he
    (Backward.endpoint hn (by omega) hl (by linarith)
      (Short.central_cost hn hl hu) (Short.near_estimate hn hl hu)
      (Short.test hn (by omega) hl))

theorem karlin_through_n_minus_five (hn : 100 ≤ n) (hk : 1 ≤ k)
    (hr : k+5 ≤ n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  by_cases hu : n-k ≤ 25
  · rcases le_total (sigma n) τ with ht|ht
    · exact short_high hn (by omega) hu ht
    exact Backward.below_cap hn (by omega) (by omega) (Short.central_prev hn (by omega) hu) hτ ht
  exact karlin_through_n_minus_twenty_six hn hk (by omega) hτ

#print axioms karlin_through_n_minus_five
end KiwiLean.R411
