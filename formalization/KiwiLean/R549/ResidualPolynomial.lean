import KiwiLean.R549.FiniteCounting
import Mathlib.Algebra.Polynomial.Derivative

/-! The genuine polynomial of the residual graph and its marked derivative. -/

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The generating polynomial of independently chosen vertices still available after `S`. -/
noncomputable def residualIndependencePolynomial (S : Finset V) : ℚ[X] :=
  ∑ t ∈ Finset.range ((residual G S).card + 1), monomial t (extensionCount G S t : ℚ)

@[simp] theorem residualIndependencePolynomial_coeff (S : Finset V) (t : ℕ) :
    (residualIndependencePolynomial G S).coeff t = (extensionCount G S t : ℚ) := by
  classical
  unfold residualIndependencePolynomial
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · have tooLarge : (residual G S).card < t := by omega
    have zero := Nat.eq_zero_of_le_zero ((extensionCount_le_choose G S t).trans_eq
      (Nat.choose_eq_zero_of_lt tooLarge))
    simp [zero]

/-- Equation (1) before taking an individual coefficient: mark a vertex and then erase it. -/
theorem derivative_residualIndependencePolynomial (S : Finset V) :
    derivative (residualIndependencePolynomial G S) =
      ∑ v ∈ residual G S, residualIndependencePolynomial G (insert v S) := by
  ext t
  rw [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff]
  simp only [residualIndependencePolynomial_coeff]
  exact_mod_cast ((Nat.mul_comm _ _).trans (marked_extension_count G S t))

end KiwiLean.R549
