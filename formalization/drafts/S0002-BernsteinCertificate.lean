import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Choose.Sum

/-! A generic exact positivity certificate for bivariate polynomial evaluations.
No numerical approximation occurs. The certificate uses the polynomial identity
obtained by homogenizing monomials with `(x + (1 - x)) ^ (n - i)`.
-/

open scoped BigOperators
open Finset

namespace KiwiLean.S0002.BernsteinCertificate

noncomputable section

/-- The nonnormalized Bernstein basis is nonnegative on the unit interval. -/
def basis (n k : ℕ) (x : ℝ) : ℝ := x ^ k * (1 - x) ^ (n - k)

theorem basis_nonneg (n k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ basis n k x := by
  unfold basis
  exact mul_nonneg (pow_nonneg hx _) (pow_nonneg (sub_nonneg.mpr hx') _)

/-- Degree elevation via the binomial identity, with only nonnegative exponents. -/
theorem monomial_elevation (n i : ℕ) (x : ℝ) :
    x ^ i = ∑ j ∈ range (n - i + 1),
      (Nat.choose (n - i) j : ℝ) * basis n (i + j) x := by
  calc
    x ^ i = x ^ i * (x + (1 - x)) ^ (n - i) := by rw [show x + (1 - x) = 1 by ring, one_pow, mul_one]
    _ = x ^ i * (∑ j ∈ range (n - i + 1),
        x ^ j * (1 - x) ^ (n - i - j) * (Nat.choose (n - i) j : ℝ)) := by rw [add_pow]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [basis, pow_add]
      rw [Nat.sub_sub]
      ring

/-- A tensor certificate with an already checked coefficient identity is
nonnegative on the full square, not merely the evaluation grid. -/
theorem tensor_nonneg (n m : ℕ) (c : ℕ → ℕ → ℝ)
    (hc : ∀ i ∈ range (n + 1), ∀ j ∈ range (m + 1), 0 ≤ c i j)
    {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    0 ≤ ∑ i ∈ range (n + 1), ∑ j ∈ range (m + 1),
      c i j * basis n i x * basis m j y := by
  apply sum_nonneg
  intro i hi
  apply sum_nonneg
  intro j hj
  exact mul_nonneg (mul_nonneg (hc i hi j hj) (basis_nonneg n i hx hx'))
    (basis_nonneg m j hy hy')

/-- Normalized Bernstein coefficients give a uniform lower bound when each
coefficient dominates the stated constant. No strictness or mesh assumptions. -/
theorem tensor_lower (n m : ℕ) (c : Fin (n + 1) → Fin (m + 1) → ℝ)
    (L : ℝ) (hc : ∀ i j, L ≤ c i j)
    (x y : Set.Icc (0 : ℝ) 1) :
    L ≤ ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      c i j * bernstein n i x * bernstein m j y := by
  calc
    L = ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        L * bernstein n i x * bernstein m j y := by
      simp only [← mul_sum, bernstein.probability, mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hc i j) bernstein_nonneg) bernstein_nonneg

end
end KiwiLean.S0002.BernsteinCertificate
