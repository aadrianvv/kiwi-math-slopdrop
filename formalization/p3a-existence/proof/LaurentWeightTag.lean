import StablePrimeOrientedBinomial
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.Degree

namespace KiwiLean.P3a
open scoped BigOperators
open LaurentPolynomial

def signedSplineDegree {σ : Type*} [Fintype σ] (w : σ→ℤ) (a : σ→₀ℕ) : ℤ :=
  ∑ i,w i*(a i : ℤ)

noncomputable def laurentTag {σ : Type*} (w : σ→ℤ) :
    MvPolynomial σ ℤ →+* LaurentPolynomial (MvPolynomial σ ℤ) :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) (fun i => C (MvPolynomial.X i) * T (w i))

theorem laurentTag_monomial {σ : Type*} [Fintype σ] (w : σ→ℤ)
    (a : σ→₀ℕ) (c : ℤ) :
    laurentTag w (MvPolynomial.monomial a c) =
      C (MvPolynomial.monomial a c) * T (signedSplineDegree w a) := by
  classical
  have ht (x : ℤ) (n : ℕ) : (T x : LaurentPolynomial (MvPolynomial σ ℤ)) ^ n = T (x*n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,←T_add,Nat.cast_succ,mul_add,mul_one]
  have hprod (s : Finset σ) (f : σ→ℤ) :
      ∏ i∈s,(T (f i) : LaurentPolynomial (MvPolynomial σ ℤ)) = T (∑ i∈s,f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,T_add]
  change MvPolynomial.eval₂ _ _ _ = _
  rw [MvPolynomial.eval₂_monomial,Finsupp.prod_of_support_subset (s:=Finset.univ)
    a (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  simp only [RingHom.comp_apply,mul_pow,←map_pow,ht,Finset.prod_mul_distrib,hprod,←map_prod,
    ←mul_assoc, ←map_mul,signedSplineDegree]
  congr 2
  rw [MvPolynomial.monomial_eq]
  rw [Finsupp.prod_of_support_subset (s:=Finset.univ) a (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]

theorem laurentTag_coeff_coeff {σ : Type*} [Fintype σ] (w : σ→ℤ)
    (P : MvPolynomial σ ℤ) (a : σ→₀ℕ) (k : ℤ) :
    ((laurentTag w P).coeff k).coeff a = if signedSplineDegree w a=k then P.coeff a else 0 := by
  classical
  conv_lhs => rw [P.as_sum,map_sum,AddMonoidAlgebra.coeff_sum]
  change ((Finsupp.lapply k : (ℤ →₀ MvPolynomial σ ℤ) →ₗ[ℤ] MvPolynomial σ ℤ)
    (∑ b∈P.support,(laurentTag w (MvPolynomial.monomial b (P.coeff b))).coeff)).coeff a = _
  rw [map_sum]
  change (∑ b∈P.support,(laurentTag w (MvPolynomial.monomial b (P.coeff b))).coeff k).coeff a = _
  rw [MvPolynomial.coeff_sum]
  have h (b : σ→₀ℕ) :
      (laurentTag w (MvPolynomial.monomial b (P.coeff b))).coeff k =
        if signedSplineDegree w b=k then MvPolynomial.monomial b (P.coeff b) else 0 := by
    rw [laurentTag_monomial, ←single_eq_C_mul_T]
    exact Finsupp.single_apply
  by_cases ha : a∈P.support
  · rw [Finset.sum_eq_single_of_mem a ha]
    · rw [h]; split <;> simp [MvPolynomial.coeff_monomial]
    · intro b _ hba
      rw [h]; split <;> simp [MvPolynomial.coeff_monomial,hba]
  · have H : P.coeff a=0 := by
      by_contra hn
      exact ha (MvPolynomial.mem_support_iff.mpr hn)
    rw [H,ite_self]
    apply Finset.sum_eq_zero
    intro b hb
    have hba : b≠a := fun he => ha (he ▸ hb)
    rw [h]; split <;> simp [MvPolynomial.coeff_monomial,hba]

#print axioms laurentTag_coeff_coeff
end KiwiLean.P3a
