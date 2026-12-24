module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Degree.Support

@[expose] public section

/-!
# The finite actual trace is unchanged by monic remainders

For a degree-D affine test, a trace is just a finite dot product
with its monomial moments. To verify that the monic moving divisor
can be removed, it suffices to check divisor times each polynomial
monomial up through the complementary degree. Division by a monic
polynomial commutes with changing coefficients. This version works
over power series without inverting a nonunit.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FiniteApolarRemainder

open Polynomial Finset
open scoped BigOperators

noncomputable section

variable {R : Type*} [CommRing R]

def moments {D : ℕ} (a : Fin (D + 1) → R) : Polynomial R →ₗ[R] R :=
  ∑ j, a j • lcoeff R j.val

theorem moments_apply {D : ℕ} (a : Fin (D + 1) → R) (g : Polynomial R) :
    moments a g = ∑ j, a j * g.coeff j.val := by
  simp [moments, smul_eq_mul]

theorem moments_monomial {D : ℕ} (a : Fin (D + 1) → R) (j : Fin (D + 1)) (c : R) :
    moments a (monomial j.val c) = a j * c := by
  classical
  rw [moments_apply, Finset.sum_eq_single j]
  · rw [coeff_monomial_same]
  · intro i _ ne
    rw [coeff_monomial_of_ne _ (fun h => ne (Fin.ext h)),mul_zero]
  · simp

/-- To test a polynomial multiple it suffices to test the possible
monomials of its quotient, over the coefficient ring itself. -/
theorem moments_mul_eq_zero {D B : ℕ} (a : Fin (D + 1) → R) (p : Polynomial R)
    (relations : ∀ j ≤ D - B, moments a (p * X ^ j) = 0)
    (g : Polynomial R) (fits : g.natDegree ≤ D - B) :
    moments a (p * g) = 0 := by
  conv_lhs => arg 2; arg 2; rw [g.as_sum_support]
  rw [mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j inSupport
  have degree := (le_natDegree_of_mem_supp j inSupport).trans fits
  have scaled : p * monomial j (g.coeff j) = g.coeff j • (p * X ^ j) := by
    rw [← C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul, ← mul_assoc, mul_comm p (C (g.coeff j)),
      mul_assoc]
  rw [scaled, map_smul, relations j degree, smul_zero]

def remainderTrace {D : ℕ} (a : Fin (D + 1) → R) (p : Polynomial R) : Polynomial R →ₗ[R] R :=
  (moments a).comp (modByMonicHom p)

theorem remainderTrace_dvd_eq_zero {D : ℕ} (a : Fin (D + 1) → R) (p : Polynomial R)
    (monic : p.Monic) (g : Polynomial R) (dv : p ∣ g) :
    remainderTrace a p g = 0 := by
  change moments a (g %ₘ p) = 0
  rw [(modByMonic_eq_zero_iff_dvd monic).mpr dv, map_zero]

theorem remainderTrace_recovers {D B : ℕ} (a : Fin (D + 1) → R) (p : Polynomial R)
    (monic : p.Monic) (degree : p.natDegree = B)
    (relations : ∀ j ≤ D - B, moments a (p * X ^ j) = 0)
    (g : Polynomial R) (fits : g.natDegree ≤ D) :
    remainderTrace a p g = moments a g := by
  have divisionFits : (g /ₘ p).natDegree ≤ D - B := by
    rw [natDegree_divByMonic _ monic, degree]
    exact Nat.sub_le_sub_right fits B
  have traceSplit := congrArg (moments a) (modByMonic_add_div g p)
  rw [map_add, moments_mul_eq_zero a p relations _ divisionFits, add_zero] at traceSplit
  exact traceSplit

theorem moments_changeCoeffs {S : Type*} [CommRing S] (φ : R →+* S)
    {D : ℕ} (a : Fin (D + 1) → R) (g : Polynomial R) :
    φ (moments a g) = moments (fun j => φ (a j)) (g.map φ) := by
  simp only [moments_apply, map_sum, map_mul, coeff_map]

theorem remainderTrace_changeCoeffs {S : Type*} [CommRing S] (φ : R →+* S)
    {D : ℕ} (a : Fin (D + 1) → R) (p : Polynomial R) (monic : p.Monic) (g : Polynomial R) :
    φ (remainderTrace a p g) = remainderTrace (fun j => φ (a j)) (p.map φ) (g.map φ) := by
  change φ (moments a (g %ₘ p)) = moments _ ((g.map φ) %ₘ (p.map φ))
  rw [moments_changeCoeffs, map_modByMonic φ monic]

end

end KiwiLean.R402.FiniteApolarRemainder
