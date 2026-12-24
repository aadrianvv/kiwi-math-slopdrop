module

public import KiwiLean.P26a.AnisotropySpecialization

public section

/-!
# A single anisotropic direction in the graded algebra

Expand the socle pairing in constant bases. The coefficient matrix of
the generic form is polynomial, so the specialization lemma applies to
any anisotropic direction in the degree-one space over the base field.
In particular one can use the sum of the vertex variables, expressed in
the chosen basis. No anisotropy after adjoining either set of variables
needs to be assumed.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.Specialization

open GradedPencil Module MvPolynomial

variable {F L R n T : Type*} [Field F] [Field L] [CommRing R] [Algebra L R]
    [Fintype n] [Fintype T] {P : Pieces L R}

private theorem expand (r : Basis n L P.R) (deg : R →ₗ[L] L) (x : P.R) :
    quad (fun i j => deg (((P.ell : R) * r i) * r j)) (r.equivFun x) =
      deg (((P.ell : R) * x) * x) := by
  conv_rhs => rw [← r.sum_equivFun x]
  simp only [Submodule.coe_sum, Finset.mul_sum, Finset.sum_mul, map_sum,
    Submodule.coe_smul_of_tower, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, quad]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable [Algebra F L] [Algebra (MvPolynomial (T ⊕ T) F) L]
    [IsFractionRing (MvPolynomial (T ⊕ T) F) L] [IsScalarTower F (MvPolynomial (T ⊕ T) F) L]

@[expose] noncomputable def coeffs (c : n → n → T → F) (i j : n) :
    MvPolynomial (T ⊕ T) F := ∑ k, X (Sum.inl k) * C (c i j k)

omit [Fintype n] [IsFractionRing (MvPolynomial (T ⊕ T) F) L] in
private theorem coefficients (t : Basis T L P.T) (r : Basis n L P.R) (deg : R →ₗ[L] L)
    (c : n → n → T → F)
    (const : ∀ i j k, algebraMap F L (c i j k) = deg (((t k : R) * r i) * r j))
    (ell : ∀ k, t.equivFun P.ell k = algebraMap (MvPolynomial (T ⊕ T) F) L (X (.inl k)))
    (i j : n) : algebraMap (MvPolynomial (T ⊕ T) F) L (coeffs c i j) =
      deg (((P.ell : R) * r i) * r j) := by
  conv_rhs => rw [← t.sum_equivFun P.ell]
  simp only [coeffs, map_sum, map_mul, Submodule.coe_sum, Finset.sum_mul,
    Submodule.coe_smul_of_tower, smul_mul_assoc, map_smul, smul_eq_mul, ell]
  apply Finset.sum_congr rfl
  intro k _
  rw [← const, IsScalarTower.algebraMap_apply F (MvPolynomial (T ⊕ T) F) L]
  rfl

variable [Infinite F]

/-- Anisotropy of the middle pairing at one base-field direction implies
the anisotropy used by the moving-pencil argument. -/
theorem one_direction (t : Basis T L P.T) (r : Basis n L P.R) (deg : R →ₗ[L] L)
    (c : n → n → T → F)
    (const : ∀ i j k, algebraMap F L (c i j k) = deg (((t k : R) * r i) * r j))
    (ell : ∀ k, t.equivFun P.ell k = algebraMap (MvPolynomial (T ⊕ T) F) L (X (.inl k)))
    (a : T → F) (ha : Anisotropic (fun i j => ∑ k, a k * c i j k)) :
    GradedPencil.Anisotropic P deg := by
  let point : T ⊕ T → F := Sum.elim a 0
  have special : Anisotropic (fun i j => eval point (coeffs c i j)) := by
    simpa only [coeffs, map_sum, map_mul, eval_X, eval_C, point, Sum.elim_inl] using ha
  have generic := anisotropic_fraction (L := L) (A := coeffs c) point special
  intro x hx
  apply r.equivFun.injective
  rw [map_zero]
  apply generic
  simp only [coefficients t r deg c const ell, expand r deg x, hx]

#print axioms one_direction

end KiwiLean.P26a.Specialization
