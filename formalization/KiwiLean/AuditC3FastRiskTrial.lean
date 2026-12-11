import KiwiLean.AuditC3Low
import Mathlib.Tactic.Ring

namespace KiwiLean.AuditC3
open Finset MeasureTheory

def riskFast (l d : ℕ) : ℚ :=
  ∑ i ∈ range (l+1),
    (-1:ℚ)^i * (l.choose i:ℚ) * (threshold l)^(d+i+1)/(d+i+1:ℕ)

theorem lowRisk_fast (l d : ℕ) : lowRisk l d = riskFast l d := by
  apply Rat.cast_injective (α := ℝ)
  rw [lowRisk_eq]
  have hex (x : ℝ) : (1-x)^l*x^d =
      ∑ i ∈ range (l+1), ((-1:ℝ)^i*(l.choose i:ℝ))*x^(d+i) := by
    rw [sub_eq_add_neg, add_comm, add_pow, sum_mul]
    apply sum_congr rfl
    intro i _
    simp only [one_pow, mul_one, pow_add]
    rw [show -x = (-1:ℝ)*x by ring, mul_pow]
    ring
  simp_rw [hex]
  rw [intervalIntegral.integral_finsetSum (f := fun i x => ((-1:ℝ)^i*(l.choose i:ℝ))*x^(d+i))
    (fun i _ => (by fun_prop : Continuous fun x : ℝ => ((-1:ℝ)^i*(l.choose i:ℝ))*x^(d+i)).intervalIntegrable _ _)]
  simp only [riskFast, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
    Rat.cast_one, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega : d+i+1 ≠ 0), sub_zero]
  push_cast
  ring

def highRiskFast (d : ℕ) : ℚ :=
  (range 7).sup' (by simp) (fun l => riskFast l d)

theorem highRisk_fast (d : ℕ) : highRisk d = highRiskFast d := by
  unfold highRisk highRiskFast
  apply sup'_congr (by simp) rfl
  intro l _
  exact lowRisk_fast l d

#print axioms highRisk_fast
end KiwiLean.AuditC3
