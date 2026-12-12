import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators

/-- Coefficients of the unique constant-one solution are computed recursively
from a coefficient oracle for its input polynomial. -/
def effectiveMahlerCoeff (β : ℕ) (k : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n=0 then 1 else
    ∑ i ∈ Finset.range (n+1), if β ∣ i then
      if _h : i/β < n then effectiveMahlerCoeff β k (i/β) * k (n-i) else 0
    else 0
termination_by n

theorem effectiveMahlerCoeff_correct {β : ℕ} (hβ : 1 < β) (K : ℤ[X]) (G : ℤ⟦X⟧)
    (hG0 : PowerSeries.constantCoeff G=1)
    (hG : G=(K:ℤ⟦X⟧)*PowerSeries.expand β (by omega) G) (n : ℕ) :
    effectiveMahlerCoeff β K.coeff n = PowerSeries.coeff n G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [effectiveMahlerCoeff]
    by_cases hn : n=0
    · simp [hn,PowerSeries.coeff_zero_eq_constantCoeff,hG0]
    · rw [ite_eq_right hn]
      have h := congrArg (PowerSeries.coeff n) hG
      rw [mul_comm (K:ℤ⟦X⟧),PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
      rw [h]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hd : i/β < n := (Nat.div_le_div_right hi').trans_lt
        (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hβ)
      simp only [PowerSeries.coeff_expand,Polynomial.coeff_coe]
      by_cases hdiv : β ∣ i
      · simp [hdiv,hd,ih _ hd]
      · simp [hdiv]

#print axioms effectiveMahlerCoeff_correct
end KiwiLean.P3a
