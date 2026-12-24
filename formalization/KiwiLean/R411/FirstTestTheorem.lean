import KiwiLean.R411.FirstTest
import KiwiLean.R411.FirstEndpoint

/-! The first Karlin test, including the two norm constraints, for every
1 ≤ k ≤ n−2. The endpoint comparison is witnessed by an actual smooth
function. No compactness or assertion about an extremizer is needed. -/
noncomputable section
namespace KiwiLean.R411
open Spline

/-- Equation (17), expressed by an admissible test instead of the supremum. -/
theorem first_test_theorem {n k : ℕ} (hk : 0 < k) (hn : k+1 < n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ reference n k * firstFactor n k ≤
      |iteratedDeriv k f 0| /
        iteratedDeriv k (fun x => (Polynomial.Chebyshev.T ℝ n).eval x) 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨g,hd,hf,hg,he⟩ := exists_bounded_first_test (show i+2 < n by omega)
  rw [chebyshev_endpoint (by omega) (by omega)]
  exact scaled_first_test (by omega) (by omega) hd hf hg he

/-- A purely rational replacement for the factor multiplying the reference jet. -/
theorem first_test_rational {n k : ℕ} (hk : 0 < k) (hn : k+1 < n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ reference n k * (rationalFactor k (n-k) : ℝ) ≤
      |iteratedDeriv k f 0| / D n k := by
  obtain ⟨f,ad,lb⟩ := first_test_theorem hk hn
  rw [chebyshev_endpoint (by omega) (by omega)] at lb
  refine ⟨f,ad,le_trans ?_ lb⟩
  exact mul_le_mul_of_nonneg_left (rationalFactor_le hk (by omega))
    (reference_pos (by omega) (by omega)).le

#print axioms first_test_theorem
#print axioms first_test_rational
end KiwiLean.R411
