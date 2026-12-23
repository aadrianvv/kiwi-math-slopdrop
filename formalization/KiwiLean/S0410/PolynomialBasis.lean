module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace KiwiLean.S0410.PolynomialBasis

open Module MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ : Type*} [Field K] [Fintype σ]

abbrev H (σ K : Type*) [Field K] (r : ℕ) := MvPolynomial.homogeneousSubmodule σ K r

abbrev Exponent (α : Type*) [Fintype α] (k : ℕ) :=
  {a : α → ℕ // (∑ x, a x) = k}

instance {α : Type*} [Fintype α] (k : ℕ) : Finite (Exponent α k) := by
  classical
    let f (a : Exponent α k) (j : α) : Fin (k+1) :=
      ⟨a.val j, by
        have bound : a.val j ≤ ∑ x, a.val x :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        rw [a.property] at bound
        exact Nat.lt_succ_of_le bound⟩
    exact Finite.of_injective f (fun _ _ h => Subtype.ext (funext (fun j =>
      congrArg Fin.val (congrFun h j))))

instance {α : Type*} [Fintype α] (k : ℕ) : Fintype (Exponent α k) := Fintype.ofFinite _

abbrev quotientPiece {σ K : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) (l : ℕ) :=
  H σ K l ⧸ (I.restrictScalars K).comap (H σ K l).subtype

omit [Fintype σ] in
theorem decompose_eq_component (p : MvPolynomial σ K) (l : ℕ) :
    (↑((DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ K)) p l) : MvPolynomial σ K) =
      MvPolynomial.homogeneousComponent l p :=
  MvPolynomial.decomposition.decompose'_apply p l

def exponentFinsuppEquiv (r : ℕ) :
    Exponent σ r ≃ {a : σ →₀ ℕ // a.degree=r} :=
  Equiv.subtypeEquiv Finsupp.equivFunOnFinite.symm (fun a => by
    rw [Finsupp.degree_eq_sum]
    rfl)

def exponentFinsupp {r : ℕ} (a : Exponent σ r) : σ →₀ ℕ :=
  (exponentFinsuppEquiv r a).val

@[simp] theorem exponentFinsupp_apply {r : ℕ} (a : Exponent σ r) (x : σ) :
    exponentFinsupp a x = a.val x := rfl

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

def exponentSum {r d : ℕ} (within : r ≤ d) (a : Exponent σ r) (b : Exponent σ (d-r)) :
    Exponent σ d :=
  ⟨fun x => a.val x+b.val x, by rw [Finset.sum_add_distrib, a.property, b.property]; omega⟩

@[simp] theorem exponentFinsupp_sum {r d : ℕ} (within : r ≤ d)
    (a : Exponent σ r) (b : Exponent σ (d-r)) :
    exponentFinsupp (exponentSum within a b) = exponentFinsupp a + exponentFinsupp b := by
  ext x
  rfl

def traceFromValues {V : Type*} [AddCommGroup V] [Module K V]
    {d : ℕ} (values : Exponent σ d → V) : H σ K d →ₗ[K] V :=
  (homogeneousBasis (K:=K) d).constr K values

@[simp] theorem traceFromValues_on_basis {V : Type*} [AddCommGroup V] [Module K V]
    {d : ℕ} (values : Exponent σ d → V) (a : Exponent σ d) :
    traceFromValues (K:=K) values (homogeneousBasis (K:=K) d a) = values a :=
  Basis.constr_basis _ K _ _

end

end KiwiLean.S0410.PolynomialBasis
