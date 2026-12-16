import KiwiLean.R398.RadialAnalytic

/-!
# The hypergeometric differential equation

The symmetric-parameter recurrence is precisely the coefficient of
zⁿ in z(1-z)F'' + (5/6-5z/3)F' - (4s/3)F. We sum each of its
parts absolutely before using the recurrence.
-/

namespace KiwiLean.R398.Arm.Transform.Radial

open KiwiLean.R404.Triangular Complex Set Filter Metric
open scoped Real Topology
noncomputable section

variable {a : ℕ → ℂ} {z : ℂ}

theorem Good.euler_sum (ga : Good a) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => n * a n * z^n) (z * powerSum (diff a) z) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
  apply ((ga.next.series hz).hasSum.mul_left z).congr_fun
  intro n
  rw [diff,pow_succ]
  ring

theorem Good.second_sum (ga : Good a) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => n * ((n:ℂ)-1) * a n * z^n)
      (z * (z * powerSum (diff (diff a)) z)) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
  apply ((ga.next.euler_sum hz).mul_left z).congr_fun
  intro n
  rw [diff,pow_succ,Nat.cast_add,Nat.cast_one]
  ring

theorem hyper_equation (s : ℂ) (hz : ‖z‖ < 1) :
    z * (1-z) * powerSum (diff (diff (coeff s 0))) z +
    (5/6 - 5/3*z) * powerSum (diff (coeff s 0)) z =
      4/3*s * powerSum (coeff s 0) z := by
  have g := coeff_good s 0
  have l := (g.next.euler_sum hz).add ((g.next.series hz).hasSum.mul_left (5/6))
  have r := ((g.second_sum hz).add ((g.euler_sum hz).mul_left (5/3))).add
    ((g.series hz).hasSum.mul_left (4/3*s))
  have eq := l.unique (r.congr_fun (g := fun n : ℕ =>
    n * diff (coeff s 0) n * z^n + 5/6 * (diff (coeff s 0) n * z^n)) (by
      intro n
      have h := coeff_succ s 0 n
      unfold lower quad at h
      unfold diff
      push_cast at *
      linear_combination z^n * h))
  unfold powerSum
  unfold powerSum at eq
  linear_combination eq

theorem powerSum_zero (a : ℕ → ℂ) : powerSum a 0 = a 0 := by
  exact ((hasSum_ite_eq 0 (a 0)).congr_fun (g := fun n => a n * (0:ℂ)^n) (by
    intro n
    by_cases h : n = 0
    · simp [h]
    · simp [h,zero_pow h])).tsum_eq

theorem powerSum_one (s : ℂ) (lo : 0 ≤ s.re) : powerSum (coeff s 0) 1 = denom s := by
  rw [← endpoint_value lo]
  simp [powerSum,endpoint]

end
end KiwiLean.R398.Arm.Transform.Radial
