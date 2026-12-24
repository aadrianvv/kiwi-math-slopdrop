module

public import KiwiLean.R401.ColexRealizationShadow
public import KiwiLean.R401.ApolarTrace
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# R401: monomial matrix of the apolar quotient

This bridge computes actual homogeneous quotient dimensions from the
matrix whose entry at exponents a,b is the top trace at a+b. No rank
hypothesis or identification with an abstract bilinear matrix is assumed.
-/

namespace KiwiLean.R401.ApolarMonomialMatrix

open scoped BigOperators
open Module MvPolynomial ColexRealizationShadow ApolarTrace

noncomputable section

variable {K σ : Type*} [Field K] [Fintype σ]

/-- The same exponent, viewed as a finitely-supported vector. -/
def exponentFinsuppEquiv (r : ℕ) :
    Exponent σ r ≃ {a : σ →₀ ℕ // a.degree=r} :=
  Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm (fun a => by
    rw [Finsupp.degree_eq_sum]
    rfl)

def exponentFinsupp {r : ℕ} (a : Exponent σ r) : σ →₀ ℕ :=
  (exponentFinsuppEquiv r a).val

@[simp] theorem exponentFinsupp_apply {r : ℕ} (a : Exponent σ r) (x : σ) :
    exponentFinsupp a x = a.val x := rfl

/-- Use the standard single-monomial basis of a homogeneous degree. -/
def homogeneousBasis (r : ℕ) : Basis (Exponent σ r) K (H σ K r) :=
  ((Finsupp.basisSingleOne (R:=K)).map
    ((AddMonoidAlgebra.supportedEquivFinsupp (R:=K) (S:=K)
      {a : σ →₀ ℕ | a.degree=r}).symm.trans
        (LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported σ K r).symm))).reindex
          (exponentFinsuppEquiv r).symm

@[simp] theorem homogeneousBasis_apply {r : ℕ} (a : Exponent σ r) :
    ((homogeneousBasis (K:=K) r a : H σ K r) : MvPolynomial σ K) =
      MvPolynomial.monomial (exponentFinsupp a) 1 := by
  classical
  rw [homogeneousBasis, Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply,
    Finsupp.coe_basisSingleOne, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  change (↑((AddMonoidAlgebra.supportedEquivFinsupp (R:=K) (S:=K)
    {a : σ →₀ ℕ | a.degree=r}).symm (Finsupp.single (exponentFinsuppEquiv r a) 1)) : MvPolynomial σ K) = _
  rw [AddMonoidAlgebra.supportedEquivFinsupp]
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  change AddMonoidAlgebra.ofCoeff (_ : (σ →₀ ℕ) →₀ K) = _
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rfl

/-- Add degrees r and d−r using the retained hypothesis r≤d. -/
def exponentSum {r d : ℕ} (within : r ≤ d) (a : Exponent σ r) (b : Exponent σ (d-r)) :
    Exponent σ d :=
  ⟨fun x => a.val x+b.val x, by rw [Finset.sum_add_distrib, a.property, b.property]; omega⟩

@[simp] theorem exponentFinsupp_sum {r d : ℕ} (within : r≤d)
    (a : Exponent σ r) (b : Exponent σ (d-r)) :
    exponentFinsupp (exponentSum within a b) = exponentFinsupp a + exponentFinsupp b := by
  ext x
  rfl

/-- A genuine top trace assigned by its values on all degree-d monomials. -/
def traceFromValues {d : ℕ} (values : Exponent σ d → K) : H σ K d →ₗ[K] K :=
  (homogeneousBasis (K:=K) d).constr K values

theorem traceFromValues_on_basis {d : ℕ} (values : Exponent σ d → K) (a : Exponent σ d) :
    traceFromValues values (homogeneousBasis d a) = values a :=
  Basis.constr_basis _ K _ _

theorem traceFromValues_mul_basis {d r : ℕ} (within : r ≤ d)
    (values : Exponent σ d → K) (a : Exponent σ r) (b : Exponent σ (d-r)) :
    extendTop (traceFromValues values)
      ((↑(homogeneousBasis (K:=K) r a) : MvPolynomial σ K) * (↑(homogeneousBasis (K:=K) (d-r) b) : MvPolynomial σ K)) =
      values (exponentSum within a b) := by
  let c := exponentSum within a b
  rw [homogeneousBasis_apply, homogeneousBasis_apply, MvPolynomial.monomial_mul_monomial,
    one_mul, ← exponentFinsupp_sum within a b, ← homogeneousBasis_apply]
  have fixed : (MvPolynomial.homogeneousComponent d
      (↑(homogeneousBasis (K:=K) d c) : MvPolynomial σ K)) = (↑(homogeneousBasis (K:=K) d c) : MvPolynomial σ K) :=
    MvPolynomial.homogeneousComponent_eq_self (homogeneousBasis d c).property
  unfold extendTop
  rw [LinearMap.comp_apply]
  have equal : (MvPolynomial.homogeneousComponent d).codRestrict (H σ K d)
      (MvPolynomial.homogeneousComponent_mem d) (↑(homogeneousBasis (K:=K) d c) : MvPolynomial σ K) =
      homogeneousBasis d c := Subtype.ext fixed
  rw [equal]
  exact traceFromValues_on_basis values c

/-- This is the full middle-degree bilinear matrix, indexed by all old,
tagged and mixed monomials, not only the potentially nonzero blocks. -/
def traceMatrix {d r : ℕ} (within : r ≤ d) (values : Exponent σ d → K) :
    Matrix (Exponent σ (d-r)) (Exponent σ r) K :=
  fun b a => values (exponentSum within a b)

set_option maxHeartbeats 1000000 in
theorem traceMatrix_eq_toMatrix {d r : ℕ} (within : r ≤ d) (values : Exponent σ d → K) :
    traceMatrix within values =
      LinearMap.toMatrix (homogeneousBasis r) (homogeneousBasis (d-r)).dualBasis
        (degreePairing (traceFromValues values) r) := by
  apply Matrix.ext
  intro b a
  rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr]
  change values (exponentSum within a b) = extendTop (traceFromValues values)
    ((↑(homogeneousBasis (K:=K) r a) : MvPolynomial σ K) * (↑(homogeneousBasis (K:=K) (d-r) b) : MvPolynomial σ K))
  exact (traceFromValues_mul_basis within values a b).symm

theorem apolar_quotientPiece_eq_traceMatrix_rank {d r : ℕ} (within : r ≤ d)
    (values : Exponent σ d → K) :
    finrank K (InverseSystemQuotient.quotientPiece (apolarIdeal (traceFromValues values)) r) =
      (traceMatrix within values).rank := by
  rw [apolar_quotientPiece_finrank, traceMatrix_eq_toMatrix,
    Matrix.rank_eq_finrank_range_toLin _ (homogeneousBasis (d-r)).dualBasis (homogeneousBasis r),
    Matrix.toLin_toMatrix]

end

end KiwiLean.R401.ApolarMonomialMatrix
