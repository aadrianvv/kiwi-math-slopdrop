module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

/-!
# R402 §4: separating the mixed jets on rank-one matrices

For a finite support point (1,t), a rank-one parameter matrix w ⊗ ξ
acts as w times ξ₁ + t ξ₂. The normalized coefficient matrix of the
powers (X+t)^l at the first s top degrees is Vandermonde. This separates
the contributions at s distinct roots with no condition on their
binary coefficient polynomials in w, if s ≤ l+1.
-/

set_option autoImplicit false

open scoped BigOperators Polynomial Matrix

namespace KiwiLean.R402.MixedJetVandermonde

/-- The coordinate substitution underlying the rank-one test. -/
theorem rankOne_action {R : Type*} [CommSemiring R] (w ξ : Fin 2 → R) (t : R) :
    (Matrix.vecMulVec w ξ).mulVec ![1, t] = (ξ 0 + t * ξ 1) • w := by
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Fin.sum_univ_two, mul_add,
    mul_comm, mul_left_comm, mul_assoc]

/-- The matrix of the top coefficients is Vandermonde times the diagonal
of the binomial factors, before any nonvanishing assumption. -/
theorem shiftPowerCoeffMatrix_det {R : Type*} [CommRing R] {s l : ℕ}
    (fits : s ≤ l + 1) (t : Fin s → R) :
    Matrix.det (fun i j : Fin s => ((Polynomial.X + Polynomial.C (t i)) ^ l).coeff (l - j.val)) =
      (Matrix.vandermonde t).det * ∏ j : Fin s, (l.choose j.val : R) := by
  have matrixIdentity :
      (fun i j : Fin s => ((Polynomial.X + Polynomial.C (t i)) ^ l).coeff (l - j.val)) =
        Matrix.vandermonde t * Matrix.diagonal (fun j : Fin s => (l.choose j.val : R)) := by
    ext i j
    have jle : j.val ≤ l := by omega
    rw [Polynomial.coeff_X_add_C_pow, Nat.sub_sub_self jle, Nat.choose_symm jle,
      Matrix.mul_diagonal, Matrix.vandermonde_apply]
  rw [matrixIdentity, Matrix.det_mul, Matrix.det_diagonal]

/-- Recover all the coefficients from s consecutive top coefficients.
The factors `l.choose j` are nonzero in characteristic zero. -/
theorem shiftPower_coefficients_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {s l : ℕ} (fits : s ≤ l + 1) {t : Fin s → R} (distinct : Function.Injective t)
    {q : Fin s → R}
    (vanishes : (∑ i, Polynomial.C (q i) * (Polynomial.X + Polynomial.C (t i)) ^ l) = 0) :
    q = 0 := by
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero distinct
  intro j
  have jle : j.val ≤ l := by omega
  have relation := congrArg (fun p : R[X] => p.coeff (l - j.val)) vanishes
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow,
    Polynomial.coeff_zero, Nat.sub_sub_self jle, Nat.choose_symm jle] at relation
  have coefficientNonzero : (l.choose j.val : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos jle).ne'
  have factored : (∑ i, q i * t i ^ j.val) * (l.choose j.val : R) = 0 := by
    rw [Finset.sum_mul]
    simpa only [mul_assoc] using relation
  exact (mul_eq_zero.mp factored).resolve_right coefficientNonzero

abbrev Binary (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K

/-- Encode the remaining xi-variables over the coefficient ring K[w₁,w₂]. -/
noncomputable def rankOneCombination {K : Type*} [CommRing K] {s : ℕ} (t : Fin s → K) (l : ℕ)
    (q : Fin s → Binary K) : MvPolynomial (Fin 2) (Binary K) :=
  ∑ i, MvPolynomial.C (q i) *
    (MvPolynomial.X 0 + MvPolynomial.C (MvPolynomial.C (t i)) * MvPolynomial.X 1) ^ l

/-- The actual direct-sum separation of all distinct support-point contributions
in the rank-one test. The coefficient polynomials in w are arbitrary. -/
theorem rankOneCombination_eq_zero {K : Type*} [Field K] [CharZero K] {s l : ℕ}
    (fits : s ≤ l + 1) {t : Fin s → K} (distinct : Function.Injective t)
    {q : Fin s → Binary K} (vanishes : rankOneCombination t l q = 0) :
    q = 0 := by
  let readCoefficients : MvPolynomial (Fin 2) (Binary K) →+* (Binary K)[X] :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 1)
  have h := congrArg readCoefficients vanishes
  have normalized :
      (∑ i, Polynomial.C (q i) * (Polynomial.X + Polynomial.C (MvPolynomial.C (t i))) ^ l) = 0 := by
    simpa [readCoefficients, rankOneCombination, map_sum] using h
  have lifted : Function.Injective (fun i : Fin s => (MvPolynomial.C (t i) : Binary K)) :=
    (MvPolynomial.C_injective (Fin 2) K).comp distinct
  exact shiftPower_coefficients_zero fits lifted normalized

/-- Equality of rank-one mixed-jet polynomials forces equality point by point. -/
theorem rankOneCombination_injective {K : Type*} [Field K] [CharZero K] {s l : ℕ}
    (fits : s ≤ l + 1) {t : Fin s → K} (distinct : Function.Injective t) :
    Function.Injective (rankOneCombination t l) := by
  intro q q' eq
  have difference : rankOneCombination t l (q - q') = 0 := by
    rw [← sub_eq_zero.mpr eq]
    simp only [rankOneCombination, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  exact sub_eq_zero.mp (rankOneCombination_eq_zero fits distinct difference)

end KiwiLean.R402.MixedJetVandermonde
