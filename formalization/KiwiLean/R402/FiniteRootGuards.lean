module

public import KiwiLean.R402.RationalFactorLocalization
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-!
# One good chart for exact powers and all root tests

The original numerator need not be monic. Retain its lead scalar
and descend its inverse, the monic factor polynomials of the
normalized equation, their Bézout witnesses, and every extra root
test through one finite denominator package. A zero test carries
an actual divisibility quotient; a nonzero test carries an actual
Bézout pair. This is enough to preserve simultaneous vanishing and
nonvanishing *at all roots* of the specified factors under any
field specialization from that principal open.
-/

namespace KiwiLean.R402.FiniteRootGuards

open scoped BigOperators
open Polynomial
open R402.RationalFactorLocalization

noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R]

private theorem descend_coprime {A F : Type*} [CommRing A] [CommRing F]
    (φ : A →+* F) (injection : Function.Injective φ) (f g a b : Polynomial A)
    (identity : a.map φ * f.map φ + b.map φ * g.map φ = 1) : IsCoprime f g := by
  refine ⟨a,b,?_⟩
  apply Polynomial.map_injective φ injection
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] using identity

/-- The input tests are genuine polynomials over the chart ring.
Each label chooses which factor it is testing. The proof does not
assume that the leading coefficient or the witnesses already live
as units over the coefficient ring. -/
theorem guarded_factorization_descends {I Z N : Type*} [Fintype I] [Fintype Z] [Fintype N]
    (p : Polynomial R) (nonzero : p ≠ 0)
    (f : I → Polynomial (FractionRing R)) (m : I → ℕ)
    (factorization : p.map (algebraMap R (FractionRing R)) =
      C (algebraMap R (FractionRing R) p.leadingCoeff) * ∏ i, f i ^ m i)
    (monic : ∀ i, (f i).Monic)
    (simple : ∀ i, IsCoprime (f i) (f i).derivative)
    (disjoint : ∀ i j, i ≠ j → IsCoprime (f i) (f j))
    (zeroAt : Z → I) (zeroTest : Z → Polynomial R)
    (zeros : ∀ k, f (zeroAt k) ∣ (zeroTest k).map (algebraMap R (FractionRing R)))
    (nonzeroAt : N → I) (nonzeroTest : N → Polynomial R)
    (nonzeros : ∀ k, IsCoprime (f (nonzeroAt k)) ((nonzeroTest k).map (algebraMap R (FractionRing R)))) :
    ∃ (q : R) (qNe : q ≠ 0) (F : I → Polynomial (Localization.Away q)),
      IsUnit (algebraMap R (Localization.Away q) p.leadingCoeff) ∧
      (p.map (algebraMap R (Localization.Away q)) =
        C (algebraMap R (Localization.Away q) p.leadingCoeff) * ∏ i, F i ^ m i) ∧
      (∀ i, (F i).map (awayToFraction qNe) = f i) ∧
      (∀ i, (F i).Monic) ∧ (∀ i, IsCoprime (F i) (F i).derivative) ∧
      (∀ i j, i ≠ j → IsCoprime (F i) (F j)) ∧
      (∀ k, F (zeroAt k) ∣ (zeroTest k).map (algebraMap R (Localization.Away q))) ∧
      (∀ k, IsCoprime (F (nonzeroAt k)) ((nonzeroTest k).map (algebraMap R (Localization.Away q)))) := by
  classical
  let Pair := {ij : I × I // ij.1 ≠ ij.2}
  choose simpleL simpleR simpleId using simple
  choose disjointL disjointR disjointId using
    fun ij : Pair => disjoint ij.val.1 ij.val.2 ij.property
  choose quotient quotientId using zeros
  choose guardL guardR guardId using nonzeros
  let data : Unit ⊕ (I ⊕ ((I × Bool) ⊕ ((Pair × Bool) ⊕ (Z ⊕ (N × Bool))))) →
      Polynomial (FractionRing R)
    | .inl _ => C (algebraMap R (FractionRing R) p.leadingCoeff)⁻¹
    | .inr (.inl i) => f i
    | .inr (.inr (.inl (i, false))) => simpleL i
    | .inr (.inr (.inl (i, true))) => simpleR i
    | .inr (.inr (.inr (.inl (ij, false)))) => disjointL ij
    | .inr (.inr (.inr (.inl (ij, true)))) => disjointR ij
    | .inr (.inr (.inr (.inr (.inl k)))) => quotient k
    | .inr (.inr (.inr (.inr (.inr (k, false))))) => guardL k
    | .inr (.inr (.inr (.inr (.inr (k, true))))) => guardR k
  obtain ⟨q,qNe,Q,comparison⟩ := exists_common_away_polynomials data
  let φ := awayToFraction qNe
  have faithful := awayToFraction_injective qNe
  let F := fun i => Q (.inr (.inl i))
  have compareF (i : I) : (F i).map φ = f i := comparison (.inr (.inl i))
  have base : φ.comp (algebraMap R (Localization.Away q)) =
      algebraMap R (FractionRing R) := RingHom.ext (awayToFraction_on_base qNe)
  have map_base (h : Polynomial R) :
      (h.map (algebraMap R (Localization.Away q))).map φ =
        h.map (algebraMap R (FractionRing R)) := by rw [Polynomial.map_map, base]
  refine ⟨q,qNe,F,?_,?_,compareF,?_,?_,?_,?_,?_⟩
  · let inverse := (Q (.inl ())).coeff 0
    have compareInv : φ inverse = (algebraMap R (FractionRing R) p.leadingCoeff)⁻¹ := by
      change φ ((Q (.inl ())).coeff 0) = _
      rw [← Polynomial.coeff_map, comparison (.inl ())]
      exact Polynomial.coeff_C_zero
    apply IsUnit.of_mul_eq_one inverse
    apply faithful
    rw [map_mul, map_one, awayToFraction_on_base qNe, compareInv]
    apply mul_inv_cancel₀
    simpa only [map_zero] using (IsFractionRing.injective R (FractionRing R)).ne
      (leadingCoeff_ne_zero.mpr nonzero)
  · apply Polynomial.map_injective φ faithful
    rw [map_base, factorization, Polynomial.map_mul, Polynomial.map_C, awayToFraction_on_base qNe,
      Polynomial.map_prod]
    apply congrArg (C (algebraMap R (FractionRing R) p.leadingCoeff) * ·)
    apply Finset.prod_congr rfl
    intro i _
    rw [Polynomial.map_pow, compareF]
  · intro i
    apply (faithful.monic_map_iff).mpr
    rw [compareF]
    exact monic i
  · intro i
    let a := Q (.inr (.inr (.inl (i, false))))
    let b := Q (.inr (.inr (.inl (i, true))))
    have ca : a.map φ = simpleL i := comparison _
    have cb : b.map φ = simpleR i := comparison _
    apply descend_coprime φ faithful _ _ a b
    rw [ca,cb,← Polynomial.derivative_map,compareF]
    exact simpleId i
  · intro i j distinct
    let ij : Pair := ⟨(i,j),distinct⟩
    let a := Q (.inr (.inr (.inr (.inl (ij, false)))))
    let b := Q (.inr (.inr (.inr (.inl (ij, true)))))
    have ca : a.map φ = disjointL ij := comparison _
    have cb : b.map φ = disjointR ij := comparison _
    apply descend_coprime φ faithful _ _ a b
    rw [ca,cb,compareF,compareF]
    exact disjointId ij
  · intro k
    let h := Q (.inr (.inr (.inr (.inr (.inl k)))))
    have ch : h.map φ = quotient k := comparison _
    refine ⟨h,?_⟩
    apply Polynomial.map_injective φ faithful
    rw [map_base, Polynomial.map_mul, compareF, ch]
    exact quotientId k
  · intro k
    let a := Q (.inr (.inr (.inr (.inr (.inr (k, false))))))
    let b := Q (.inr (.inr (.inr (.inr (.inr (k, true))))))
    have ca : a.map φ = guardL k := comparison _
    have cb : b.map φ = guardR k := comparison _
    apply descend_coprime φ faithful _ _ a b
    rw [ca,cb,compareF,map_base]
    exact guardId k

/-- A zero and a nonzero test certified against the localized
factor both survive at every specialized root of that factor. -/
theorem specialized_root_tests {A F : Type*} [CommRing A] [Field F]
    (φ : A →+* F) (f z n : Polynomial A) (root : F)
    (vanishes : f ∣ z) (avoids : IsCoprime f n)
    (isRoot : (f.map φ).eval root = 0) :
    (z.map φ).eval root = 0 ∧ (n.map φ).eval root ≠ 0 := by
  obtain ⟨q, identity⟩ := vanishes
  constructor
  · rw [identity, Polynomial.map_mul, Polynomial.eval_mul, isRoot, zero_mul]
  · intro test
    obtain ⟨a,b,cert⟩ := avoids
    have evaluated := congrArg (fun u : Polynomial A => (u.map φ).eval root) cert
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, isRoot, test, mul_zero, add_zero] at evaluated
    exact zero_ne_one evaluated

end

end KiwiLean.R402.FiniteRootGuards
