module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Monic

@[expose] public section

/-!
# A finite rational polynomial family descends to one localization

Choose a common nonzero denominator for the coefficients in the
finite supports. Each coefficient is then an exact fraction in
the localization away from that denominator. Polynomial mapping
recovers the original finite family; injectivity of the map back
to the fraction field transports its factorizations and monicity.
This is algebraic descent of *supplied* rational factors.
-/

namespace KiwiLean.R402.RationalFactorLocalization

open scoped BigOperators nonZeroDivisors
open Polynomial

noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The actual comparison homomorphism from a principal
localization back into the ambient fraction field. -/
def awayToFraction {q : R} (qNe : q≠0) : Localization.Away q →+* FractionRing R :=
  IsLocalization.Away.lift q (g:=algebraMap R (FractionRing R))
    ((show algebraMap R (FractionRing R) q ≠ 0 from
      fun h => qNe ((IsFractionRing.injective R (FractionRing R)) (h.trans (map_zero _).symm))).isUnit)

theorem awayToFraction_on_base {q : R} (qNe : q≠0) (x : R) :
    awayToFraction qNe (algebraMap R (Localization.Away q) x) = algebraMap R (FractionRing R) x :=
  IsLocalization.Away.lift_eq _ _ _

theorem awayToFraction_injective {q : R} (qNe : q≠0) : Function.Injective (awayToFraction qNe) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers q) (awayToFraction qNe)).mpr
  intro x y
  simp only [awayToFraction_on_base]
  constructor
  · intro eq
    simpa only [awayToFraction_on_base] using congrArg (awayToFraction qNe) eq
  · intro eq
    exact congrArg (algebraMap R (Localization.Away q)) ((IsFractionRing.injective R (FractionRing R)) eq)

/-- Simultaneously make finitely many rational polynomials integral
over a single principal localization, without changing any polynomial. -/
theorem exists_common_away_polynomials {I : Type*} [Fintype I]
    (P : I → Polynomial (FractionRing R)) :
    ∃ (q : R) (qNe : q≠0) (Q : I → Polynomial (Localization.Away q)),
      ∀ i, (Q i).map (awayToFraction qNe) = P i := by
  classical
  let J := Σ i, ↥(P i).support
  let coefficients : J → FractionRing R := fun j => (P j.1).coeff j.2.val
  obtain ⟨denom,lifts⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ coefficients
  choose numerator equation using lifts
  let q : R := denom
  have qNe : q≠0 := nonZeroDivisors.coe_ne_zero denom
  let xq : Submonoid.powers q := ⟨q,1,pow_one q⟩
  let localCoefficient (j : J) : Localization.Away q :=
    IsLocalization.mk' (Localization.Away q) (numerator j) xq
  have coefficient_eq (j : J) : awayToFraction qNe (localCoefficient j) = coefficients j := by
    change awayToFraction qNe (IsLocalization.mk' (Localization.Away q) (numerator j) xq) = coefficients j
    unfold awayToFraction IsLocalization.Away.lift
    rw [IsLocalization.lift_mk'_spec]
    simpa only [Algebra.smul_def] using equation j
  let Q (i : I) : Polynomial (Localization.Away q) :=
    ∑ j ∈ (P i).support.attach, monomial j.val (localCoefficient ⟨i,j⟩)
  refine ⟨q,qNe,Q,?_⟩
  intro i
  calc
    (Q i).map (awayToFraction qNe) = ∑ j ∈ (P i).support.attach, monomial j.val ((P i).coeff j.val) := by
      dsimp [Q]
      rw [Polynomial.map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Polynomial.map_monomial,coefficient_eq]
    _ = _ := by
      calc
        _ = ∑ j ∈ (P i).support, monomial j ((P i).coeff j) :=
          Finset.sum_attach (P i).support (fun j => monomial j ((P i).coeff j))
        _ = _ := Polynomial.sum_monomial_eq (P i)

/-- A genuine rational factorization of a chart-polynomial input
already holds after one exact localization for the finite factors. -/
theorem factorization_descends_to_away {I : Type*} [Fintype I]
    (p : Polynomial R) (f : I → Polynomial (FractionRing R)) (m : I → ℕ)
    (factorization : p.map (algebraMap R (FractionRing R)) = ∏ i, f i ^ m i)
    (monic : ∀ i, (f i).Monic) :
    ∃ (q : R) (qNe : q≠0) (F : I → Polynomial (Localization.Away q)),
      (p.map (algebraMap R (Localization.Away q)) = ∏ i, F i ^ m i) ∧
      (∀ i, (F i).map (awayToFraction qNe) = f i) ∧ (∀ i, (F i).Monic) := by
  obtain ⟨q,qNe,F,compares⟩ := exists_common_away_polynomials f
  refine ⟨q,qNe,F,?_,compares,?_⟩
  · apply Polynomial.map_injective _ (awayToFraction_injective qNe)
    have comp : (awayToFraction qNe).comp (algebraMap R (Localization.Away q)) =
        algebraMap R (FractionRing R) := RingHom.ext (awayToFraction_on_base qNe)
    rw [Polynomial.map_map,comp,factorization,Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [Polynomial.map_pow,compares]
  · intro i
    apply ((awayToFraction_injective qNe).monic_map_iff).mpr
    rw [compares]
    exact monic i

end

end KiwiLean.R402.RationalFactorLocalization
