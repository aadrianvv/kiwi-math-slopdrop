import MahlerPolynomialStates
import Mathlib.Algebra.Polynomial.Expand

namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators Classical

/-- Reassembly of all polynomial digit sections. For a state multiplier
apply this to the product with the Mahler step polynomial. -/
theorem polynomial_digit_reassembly {R : Type*} [CommSemiring R] {β : ℕ}
    (hβ : 0 < β) (P : R[X]) :
    P = ∑ j ∈ Finset.range β, Polynomial.X^j *
      Polynomial.expand R β (digitSectionPolynomial β j P) := by
  ext n
  let j0 := n % β
  have hj0 : j0 ∈ Finset.range β := Finset.mem_range.mpr (Nat.mod_lt n hβ)
  have he : β*(n/β)+j0 = n := Nat.div_add_mod n β
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem j0 hj0]
  · have hn : n - j0 = β*(n/β) := by omega
    rw [Polynomial.coeff_X_pow_mul',ite_eq_left (show j0 ≤ n by omega),hn,
      Polynomial.coeff_expand_mul' hβ,coeff_digitSectionPolynomial _ _ hβ, he]
  · intro j hj hne
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hjn : j ≤ n
    · have hnot : ¬ β ∣ n-j := by
        rintro ⟨q,hq⟩
        have hnj : n = β*q+j := by omega
        have hJ : j < β := Finset.mem_range.mp hj
        have hmod : n % β = j := by
          rw [hnj, Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hJ, zero_add,
            Nat.mod_eq_of_lt hJ]
        exact hne hmod.symm
      rw [ite_eq_left hjn,Polynomial.coeff_expand hβ,ite_eq_right hnot]
    · rw [ite_eq_right hjn]

#print axioms polynomial_digit_reassembly
end KiwiLean.P3a
