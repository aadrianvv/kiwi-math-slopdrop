import KiwiLean.P16a.Sharp
import PrimeNumberTheoremAnd.MediumPNT

/-! The prime number theorem enters the small-excess proof only through
the pairing of large primes. -/
namespace KiwiLean.P16a
open Filter Real Asymptotics
open scoped Nat.Prime

theorem sharp_error {A : ℕ} {t : ℕ → ℕ} (ht : ∀ᶠ n in atTop, 1 ≤ t n)
    (ho : (fun n => (t n:ℝ)) =o[atTop]
      (fun n : ℕ => (n:ℝ)^((1:ℝ)/3)/(log n)^(A+1))) :
    (fun n => (f (π n+t n) n:ℝ) - 2*π n.sqrt) =o[atTop]
      (fun n : ℕ => (π n.sqrt:ℝ)/(log n)^A) :=
  sharp_of_theta (theta_of_medium_pnt MediumPNT) ht ho

theorem sharp_equivalent {t : ℕ → ℕ} (ht : ∀ᶠ n in atTop, 1 ≤ t n)
    (ho : (fun n => (t n:ℝ)) =o[atTop]
      (fun n : ℕ => (n:ℝ)^((1:ℝ)/3)/log n)) :
    (fun n => (f (π n+t n) n:ℝ)) ~[atTop] (fun n => 2*(π n.sqrt:ℝ)) := by
  have h := sharp_error (A := 0) ht (by simpa only [Nat.zero_add,pow_one] using ho)
  simp only [pow_zero, div_one] at h
  exact h.const_mul_right (by norm_num : (2:ℝ) ≠ 0)

end KiwiLean.P16a
