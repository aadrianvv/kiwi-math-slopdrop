import KiwiLean.R411.WindowComparison
import KiwiLean.R411.TinyTest
import KiwiLean.R411.KarlinTerminal
import KiwiLean.R411.FourKnotWitness

/-! # Karlin's endpoint conjecture in every order up through sixteen -/
namespace KiwiLean.R411
open Set RationalJets Spline
variable {n k : ℕ} {τ : ℝ}

theorem karlin_sixteen (hn : n ≤ 16) (hk : 1 ≤ k) (hr : k < n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  by_cases h : n ≤ k+3
  · exact karlin_terminal hk hr h hτ
  have hv : k+4 ≤ n := by omega
  by_cases ht : n ≤ 6
  · obtain ⟨hp,hc⟩ := tiny_data (by omega) ht hk hv
    exact karlin_of_windows (by omega) hτ hp (tiny_test (by omega) ht hk hv) hc
  let i : Fin 10 := ⟨n-7,by omega⟩
  have he : n = Four.order i := by unfold Four.order; dsimp [i]; omega
  rw [he] at hv ⊢
  obtain ⟨hp,hc⟩ := checked i ⟨k,by omega⟩ hk hv
  refine karlin_of_windows (by omega) hτ hp ⟨Four.test i,
    admissible_of_test (Four.test_admissible i),?_⟩ hc
  rw [Four.test_endpoint_signed i k (by omega) hk,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    one_mul,Rat.cast_mul,d_cast]
  exact mul_le_mul (le_abs_self _) (le_abs_self _) (by unfold D; positivity) (abs_nonneg _)

#print axioms karlin_sixteen
end KiwiLean.R411
