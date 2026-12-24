import Mathlib

/-! A telescoping upper bound for the step-two mesh sum. -/
namespace KiwiLean.P6b
open Finset
noncomputable section

private theorem two_step_pow (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (2*(n:ℝ)) * x^(n-1) ≤ (x+2)^n-x^n := by
  have H := pow_add_mul_le_add_pow hx (show 0 ≤ 2*x+2 by positivity) n
  linarith only [H]

theorem two_step_pow_sum (n K L : ℕ) :
    (2*(n:ℝ)) * (∑ r ∈ range (K/2+1), ((K : ℝ)-2*r+L)^(n-1)) ≤
      ((K:ℝ)+L+2)^n := by
  suffices h : ∀ M ≤ K/2+1, (2*(n:ℝ)) *
      (∑ r ∈ range M, ((K : ℝ)-2*r+L)^(n-1)) ≤
      ((K:ℝ)+L+2)^n - ((K:ℝ)-2*M+L+2)^n by
    exact (h (K/2+1) le_rfl).trans (sub_le_self _ (pow_nonneg (by
      have hN : 2*(K/2) ≤ K := by omega
      have hR : (2:ℝ)*((K/2 : ℕ):ℝ) ≤ K := by exact_mod_cast hN
      push_cast
      linarith) _))
  intro M
  induction M with
  | zero =>
    intro _
    simp
  | succ M ih =>
    intro hm
    have hM : 2*M ≤ K := by omega
    have hMR : (2:ℝ)*M ≤ K := by exact_mod_cast hM
    have hp := two_step_pow n (show 0 ≤ (K:ℝ)-2*M+L by linarith [Nat.cast_nonneg (α := ℝ) L])
    rw [sum_range_succ, mul_add]
    have hi := ih (by omega)
    rw [show (K:ℝ)-2*(M+1:ℕ)+L+2 = (K:ℝ)-2*M+L by push_cast; ring]
    linarith only [hp,hi]

#print axioms two_step_pow_sum
end
end KiwiLean.P6b
