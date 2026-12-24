module

public import KiwiLean.R192.RankOneMixedDiscriminant
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section

/-!
# Expand the actual determinant by its row selections

The squarefree coefficient retains exactly those row selections whose
multiplicity at every label is one. The expansion works over any
commutative coefficient ring.
-/

namespace KiwiLean.R192.MixedDiscriminantExpansion

open Matrix MvPolynomial RankOneMixedDiscriminant
open scoped BigOperators
noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

def selectedRows (A : Fin n → Matrix (Fin n) (Fin n) R) (g : Fin n → Fin n) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => A (g i) i j

def occupancy (g : Fin n → Fin n) : Fin n →₀ ℕ :=
  ∑ i, Finsupp.single (g i) 1

theorem det_slotPolynomial_expand (A : Fin n → Matrix (Fin n) (Fin n) R) :
    (slotPolynomial A).det =
      ∑ g : Fin n → Fin n, (∏ i, (X (g i) : MvPolynomial (Fin n) R)) *
        C (selectedRows A g).det := by
  let f := (Matrix.detRowAlternating :
    (Fin n → MvPolynomial (Fin n) R) [⋀^Fin n]→ₗ[MvPolynomial (Fin n) R] MvPolynomial (Fin n) R).toMultilinearMap
  let rows (i k : Fin n) : Fin n → MvPolynomial (Fin n) R := fun j => C (A k i j)
  calc
    _ = f (fun i => ∑ k, (X k : MvPolynomial (Fin n) R) • rows i k) := by
      change f (slotPolynomial A) = _
      congr 1
      funext i j
      simp only [slotPolynomial, rows, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = ∑ g : Fin n → Fin n, f (fun i => (X (g i) : MvPolynomial (Fin n) R) • rows i (g i)) :=
      f.map_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      rw [f.map_smul_univ]
      change (∏ i, X (g i)) * ((C : R →+* MvPolynomial (Fin n) R).mapMatrix (selectedRows A g)).det =
        (∏ i, X (g i)) * C (selectedRows A g).det
      rw [← (C : R →+* MvPolynomial (Fin n) R).map_det]

private theorem prod_X_selection (g : Fin n → Fin n) (s : Finset (Fin n)) :
    (∏ i ∈ s, (X (g i) : MvPolynomial (Fin n) R)) =
      monomial (∑ i ∈ s, Finsupp.single (g i) 1) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s notIn ih =>
    rw [Finset.prod_insert notIn, Finset.sum_insert notIn, ih, X, monomial_mul_monomial, one_mul]

theorem unnormalizedMixed_eq_selected_sum (A : Fin n → Matrix (Fin n) (Fin n) R) :
    unnormalizedMixed A =
      ∑ g : Fin n → Fin n, if squarefreeDegree n = occupancy g then
        (selectedRows A g).det else 0 := by
  rw [unnormalizedMixed, det_slotPolynomial_expand, coeff_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [prod_X_selection, mul_comm, C_mul_monomial, mul_one, coeff_monomial]
  split <;> simp_all [occupancy, eq_comm]

end

end KiwiLean.R192.MixedDiscriminantExpansion
