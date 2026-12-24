module

public import KiwiLean.R402.RationalFactorLocalization
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-!
# Squarefree and disjoint factors stay so on the chosen open

Include all Bézout witness polynomials in the finite denominator
clearing, not only the factors. Their equalities then descend to
the same principal localization and survive any specialization to
a field. Thus supplied derivative-coprime and pairwise coprime
factors do not acquire multiple or shared roots on that open.
This is not an assumption that a repeated specialization remains
repeated: the exact generic powered factorization is preserved.
-/

namespace KiwiLean.R402.CoprimeFactorSpecialization

open scoped BigOperators
open Polynomial
open R402.RationalFactorLocalization

noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R]

private abbrev DistinctPair (I : Type*) := {ij : I × I // ij.1 ≠ ij.2}

/-- Descend a supplied rational factorization, both kinds of Bézout
certificates, and the same multiplicities through one common
nonzero denominator. -/
theorem coprime_factorization_descends {I : Type*} [Fintype I]
    (p : Polynomial R) (f : I → Polynomial (FractionRing R)) (m : I → ℕ)
    (factorization : p.map (algebraMap R (FractionRing R)) = ∏ i, f i ^ m i)
    (monic : ∀ i, (f i).Monic)
    (simple : ∀ i, IsCoprime (f i) (f i).derivative)
    (disjoint : ∀ i j, i≠j → IsCoprime (f i) (f j)) :
    ∃ (q : R) (qNe : q≠0) (F : I → Polynomial (Localization.Away q)),
      (p.map (algebraMap R (Localization.Away q)) = ∏ i, F i ^ m i) ∧
      (∀ i, (F i).map (awayToFraction qNe) = f i) ∧ (∀ i, (F i).Monic) ∧
      (∀ i, IsCoprime (F i) (F i).derivative) ∧ (∀ i j, i≠j → IsCoprime (F i) (F j)) := by
  classical
  choose u v uv using simple
  choose a b ab using fun ij : DistinctPair I => disjoint ij.val.1 ij.val.2 ij.property
  let T := I ⊕ ((I × Bool) ⊕ (DistinctPair I × Bool))
  let package : T → Polynomial (FractionRing R)
    | .inl i => f i
    | .inr (.inl (i, false)) => u i
    | .inr (.inl (i, true)) => v i
    | .inr (.inr (ij, false)) => a ij
    | .inr (.inr (ij, true)) => b ij
  obtain ⟨q,qNe,Q,compares⟩ := exists_common_away_polynomials package
  let φ := awayToFraction qNe
  have inj := awayToFraction_injective qNe
  let F : I → Polynomial (Localization.Away q) := fun i => Q (.inl i)
  have comparesF (i : I) : (F i).map φ = f i := compares (.inl i)
  refine ⟨q,qNe,F,?_,comparesF,?_,?_,?_⟩
  · apply Polynomial.map_injective φ inj
    have comp : φ.comp (algebraMap R (Localization.Away q)) =
        algebraMap R (FractionRing R) := RingHom.ext (awayToFraction_on_base qNe)
    rw [Polynomial.map_map,comp,factorization,Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Polynomial.map_pow,comparesF]
  · intro i
    apply (inj.monic_map_iff).mpr
    rw [comparesF]
    exact monic i
  · intro i
    let U := Q (.inr (.inl (i, false)))
    let V := Q (.inr (.inl (i, true)))
    have compU : U.map φ = u i := compares (.inr (.inl (i, false)))
    have compV : V.map φ = v i := compares (.inr (.inl (i, true)))
    refine ⟨U,V,?_⟩
    apply Polynomial.map_injective φ inj
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_one,
      compU,compV,← Polynomial.derivative_map,comparesF]
    exact uv i
  · intro i j ne
    let ij : DistinctPair I := ⟨(i,j),ne⟩
    let A := Q (.inr (.inr (ij, false)))
    let B := Q (.inr (.inr (ij, true)))
    have compA : A.map φ = a ij := compares (.inr (.inr (ij, false)))
    have compB : B.map φ = b ij := compares (.inr (.inr (ij, true)))
    refine ⟨A,B,?_⟩
    apply Polynomial.map_injective φ inj
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_one,
      compA,compB,comparesF,comparesF]
    exact ab ij

/-- These are actual certificates after any specialization of the
localized coefficient ring, not just nonvanishing assumptions. -/
theorem specialize_coprime_factors {A B I : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (F : I → Polynomial A)
    (simple : ∀ i, IsCoprime (F i) (F i).derivative)
    (disjoint : ∀ i j, i≠j → IsCoprime (F i) (F j)) :
    (∀ i, IsCoprime ((F i).map φ) ((F i).map φ).derivative) ∧
      (∀ i j, i≠j → IsCoprime ((F i).map φ) ((F j).map φ)) := by
  constructor
  · intro i
    rw [Polynomial.derivative_map]
    exact (simple i).map (Polynomial.mapRingHom φ)
  · intro i j ne
    exact (disjoint i j ne).map (Polynomial.mapRingHom φ)

end

end KiwiLean.R402.CoprimeFactorSpecialization
