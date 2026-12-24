module

public import KiwiLean.P26a.ParameterPivots
public import Mathlib.RingTheory.MvPolynomial.Localization

public section

/-!
# Integral polynomial representatives

Clear the denominators of a finite tuple in the rational function
field in two steps, first the polynomial denominators, then the
rational denominators of all coefficients simultaneously.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Lift

noncomputable section

open MvPolynomial
open scoped nonZeroDivisors

variable {σ J : Type*}

abbrev Functions (σ F : Type*) [Field F] := FractionRing (MvPolynomial σ F)

@[expose] def specialize (σ F : Type*) [Field F] :
    MvPolynomial σ ℤ →+* Functions σ F :=
  (algebraMap (MvPolynomial σ F) (Functions σ F)).comp
    (MvPolynomial.map (Int.castRingHom F))

theorem injective (σ : Type*) : Function.Injective (specialize σ ℚ) :=
  (IsFractionRing.injective (MvPolynomial σ ℚ) (Functions σ ℚ)).comp
    (MvPolynomial.map_injective (σ := σ) (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)))

theorem specialize_X (F : Type*) [Field F] (i : σ) :
    specialize σ F (X i) = algebraMap (MvPolynomial σ F) _ (X i) := by
  rw [specialize,RingHom.comp_apply,map_X]

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem clear_rational [Finite J] (p : J → MvPolynomial σ ℚ) :
    ∃ (q : J → MvPolynomial σ ℤ) (b : MvPolynomial σ ℚ),
      b ≠ 0 ∧ ∀ j, MvPolynomial.map (Int.castRingHom ℚ) (q j) = b * p j := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    ((ℤ⁰).map (MvPolynomial.C (σ := σ))) p
  have ne : b.val ≠ 0 := by
    obtain ⟨n,hn,eq⟩ := b.property
    rw [← eq]
    exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (nonZeroDivisors.ne_zero hn)
  have inj := MvPolynomial.map_injective (σ := σ) (Int.castRingHom ℚ)
    (Int.cast_injective (α := ℚ))
  choose q hq using show ∀ j, ∃ q : MvPolynomial σ ℤ,
      algebraMap _ (MvPolynomial σ ℚ) q = b.val • p j from hb
  refine ⟨q,_,(map_ne_zero_iff _ inj).mpr ne,fun j => ?_⟩
  have eq := hq j
  rw [Algebra.smul_def, MvPolynomial.algebraMap_def] at eq
  exact eq

theorem clear_denominators [Finite J] (p : J → Functions σ ℚ) :
    ∃ (q : J → MvPolynomial σ ℤ) (b : Functions σ ℚ),
      b ≠ 0 ∧ ∀ j, specialize σ ℚ (q j) = b * p j := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    ((MvPolynomial σ ℚ)⁰) p
  let g := algebraMap (MvPolynomial σ ℚ) (Functions σ ℚ)
  have inj : Function.Injective g := IsFractionRing.injective _ _
  choose r hr using show ∀ j, ∃ r : MvPolynomial σ ℚ, g r = b.val • p j from hb
  obtain ⟨q,c,nz,eq⟩ := clear_rational r
  refine ⟨q,g c * g b.val,mul_ne_zero ((map_ne_zero_iff _ inj).mpr nz)
    ((map_ne_zero_iff _ inj).mpr (nonZeroDivisors.ne_zero b.property)),fun j => ?_⟩
  change g (MvPolynomial.map (Int.castRingHom ℚ) (q j)) = _
  rw [eq,map_mul,hr,Algebra.smul_def,mul_assoc]

#print axioms clear_denominators

end

end KiwiLean.P26a.FaceRing.Lift
