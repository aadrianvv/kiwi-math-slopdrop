import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem smoke_sum_factor (s : Finset ℕ) (f : ℕ → ℤ) (a : ℤ) :
    (∑ i ∈ s, a * f i) = a * (∑ i ∈ s, f i) := by
  rw [Finset.mul_sum]

theorem smoke_ring (a b : ℤ) : (a + b)^2 = a^2 + 2*a*b + b^2 := by
  ring

#print axioms smoke_sum_factor
#print axioms smoke_ring
