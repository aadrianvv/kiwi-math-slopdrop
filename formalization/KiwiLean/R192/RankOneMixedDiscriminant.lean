module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The determinant coefficient for rank-one mixed discriminants

The squarefree coefficient of det(Σ Xᵢ Aᵢ) is the unnormalized mixed
discriminant. For rank-one columns it is literally the square of the
determinant of the column matrix, over any commutative ring.
-/

namespace KiwiLean.R192.RankOneMixedDiscriminant

open Matrix MvPolynomial
open scoped BigOperators

variable {R : Type*} [CommRing R] {n : ℕ}

def rankOneSlots (V : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    Matrix (Fin n) (Fin n) R := fun j k => V j i * V k i

noncomputable def slotPolynomial (A : Fin n → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  fun j k => ∑ i, X i * C (A i j k)

noncomputable def squarefreeDegree (n : ℕ) : Fin n →₀ ℕ :=
  Finsupp.indicator Finset.univ (fun _ _ => 1)

noncomputable def unnormalizedMixed (A : Fin n → Matrix (Fin n) (Fin n) R) : R :=
  (slotPolynomial A).det.coeff (squarefreeDegree n)

theorem slotPolynomial_rankOne (V : Matrix (Fin n) (Fin n) R) :
    slotPolynomial (rankOneSlots V) =
      V.map C * Matrix.diagonal (fun i => (X i : MvPolynomial (Fin n) R)) * (V.map C)ᵀ := by
  apply Matrix.ext
  intro i j
  unfold slotPolynomial
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [rankOneSlots, Matrix.map_apply, map_mul]
  ring

theorem det_rankOne_slotPolynomial (V : Matrix (Fin n) (Fin n) R) :
    (slotPolynomial (rankOneSlots V)).det =
      C (V.det ^ 2) * ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) := by
  have mapDet : (V.map (C : R →+* MvPolynomial (Fin n) R)).det = C V.det :=
    ((C : R →+* MvPolynomial (Fin n) R).map_det V).symm
  rw [slotPolynomial_rankOne, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, mapDet, map_pow]
  ring

theorem unnormalizedMixed_rankOne (V : Matrix (Fin n) (Fin n) R) :
    unnormalizedMixed (rankOneSlots V) = V.det ^ 2 := by
  unfold unnormalizedMixed
  rw [det_rankOne_slotPolynomial, coeff_C_mul]
  have one : (∏ i : Fin n, (X i : MvPolynomial (Fin n) R)).coeff (squarefreeDegree n) = 1 := by
    simpa [pow_one, squarefreeDegree] using
      (coeff_prod_X_pow (R := R) (squarefreeDegree n) (fun _ => 1) Finset.univ)
  rw [one, mul_one]

end KiwiLean.R192.RankOneMixedDiscriminant
