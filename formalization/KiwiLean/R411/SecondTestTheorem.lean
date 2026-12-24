import KiwiLean.R411.FirstTestTheorem
import KiwiLean.R411.SecondTest
import KiwiLean.R411.SecondEndpoint

/-! # The two Karlin endpoint tests with the original constraints

The right side is the actual derivative ratio of an admissible
function. Choosing the better of the two tests gives the maximum
without asking for an extremizer. -/
namespace KiwiLean.R411
open Real Spline

/-- Equation (18), throughout the stated parameter range. -/
theorem second_test_theorem {n k : ℕ} {z : ℝ} (hn : 11 ≤ n) (hk : 0 < k)
    (hi : k+1 < n) (hz : 0 < z) (hu : z ≤ 1.5) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ reference n k * secondFactor n k z ≤
      |iteratedDeriv k f 0| /
        iteratedDeriv k (fun x => (Polynomial.Chebyshev.T ℝ n).eval x) 1 := by
  have hp : 0 < 2*(n:ℝ)/π - 1.5*z := by
    have H : 11 ≤ (n:ℝ) := by exact_mod_cast hn
    rw [sub_pos, lt_div_iff₀ pi_pos]
    nlinarith only [H,hu,pi_lt_four,mul_nonneg hz.le (sub_nonneg.mpr pi_lt_four.le)]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [chebyshev_endpoint (by omega) (by omega)]
  exact scaled_second_test hn hi hz (exists_bounded_fractional_test hn hi hz hp)

/-- Choose an admissible witness attaining the stronger lower bound. -/
theorem both_endpoint_tests {n k : ℕ} {z : ℝ} (hn : 11 ≤ n) (hk : 0 < k)
    (hi : k+1 < n) (hz : 0 < z) (hu : z ≤ 1.5) :
    ∃ f : ℝ → ℝ, Admissible n f ∧
      reference n k * max (firstFactor n k) (secondFactor n k z) ≤
        |iteratedDeriv k f 0| / D n k := by
  rw [← chebyshev_endpoint (by omega : 0 < n) (by omega : k ≤ n)]
  rcases le_total (firstFactor n k) (secondFactor n k z) with h|h
  · rw [max_eq_right h]
    exact second_test_theorem hn hk hi hz hu
  · rw [max_eq_left h]
    exact first_test_theorem hk hi

#print axioms second_test_theorem
#print axioms both_endpoint_tests
end KiwiLean.R411
