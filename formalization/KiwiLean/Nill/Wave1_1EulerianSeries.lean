import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

open scoped Polynomial PowerSeries
namespace KiwiLean.Wave1_1

noncomputable def shiftedEulerian : ℕ → ℝ[X]
  | 0 => 1
  | d+1 => Polynomial.C ((d : ℝ)+1) * Polynomial.X * shiftedEulerian d +
      Polynomial.X * (1-Polynomial.X) * (shiftedEulerian d).derivative

noncomputable def powerValues (d : ℕ) : ℝ⟦X⟧ := PowerSeries.mk (fun n => (n : ℝ)^d)

theorem powerValues_succ (d : ℕ) :
    powerValues (d+1) = PowerSeries.derivative (powerValues d) * PowerSeries.X := by
  ext n
  have h := PowerSeries.coeff_mul_X_pow' (PowerSeries.derivative (powerValues d)) 1 n
  rw [pow_one] at h
  rw [h]
  cases n with
  | zero => simp [powerValues]
  | succ n =>
    simp [powerValues, PowerSeries.coeff_derivative, pow_succ, Nat.cast_add]

theorem eulerian_times_series (d : ℕ) :
    ((shiftedEulerian d : ℝ[X]) : ℝ⟦X⟧) =
      (1-(PowerSeries.X : ℝ⟦X⟧)) ^ (d+1) * powerValues d := by
  induction d with
  | zero =>
    simp only [shiftedEulerian, Polynomial.coe_one, Nat.zero_add, pow_one, sub_mul, one_mul]
    ext n
    rw [map_sub]
    have h := PowerSeries.coeff_mul_X_pow' (powerValues 0) 1 n
    rw [pow_one] at h
    rw [mul_comm (PowerSeries.X : ℝ⟦X⟧), h]
    cases n with
    | zero => simp [powerValues]
    | succ n => simp [powerValues, PowerSeries.coeff_one]
  | succ d ih =>
    let X₀ : ℝ⟦X⟧ := PowerSeries.X
    let A : ℝ⟦X⟧ := 1-X₀
    let S := powerValues d
    have hA : PowerSeries.derivative A = -1 := by simp [A, X₀]
    have hder := congrArg (PowerSeries.derivative : ℝ⟦X⟧ → ℝ⟦X⟧) ih
    rw [PowerSeries.derivative_coe, Derivation.leibniz, Derivation.leibniz_pow] at hder
    change ((shiftedEulerian d).derivative : ℝ⟦X⟧) =
      A ^ (d+1) • (PowerSeries.derivative S) +
       S • ((d+1) • A ^ (d+1-1) • (PowerSeries.derivative A)) at hder
    rw [hA, Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul] at hder
    simp only [shiftedEulerian, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C]
    rw [ih, hder, powerValues_succ]
    change PowerSeries.C ((d : ℝ)+1) * X₀ * (A^(d+1)*S) +
      X₀*A*(A^(d+1)*PowerSeries.derivative S + S*((d+1 : ℕ)* (A^d * (-1)))) =
      A^(d+2) * (PowerSeries.derivative S * X₀)
    rw [map_add, map_natCast, map_one]
    push_cast
    ring

#print axioms eulerian_times_series
end KiwiLean.Wave1_1


