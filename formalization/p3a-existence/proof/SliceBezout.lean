import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.FieldDivision
namespace KiwiLean.P3a
open Polynomial
open scoped nonZeroDivisors

/-- Clear the denominators of a Bézout identity in a one-variable
fraction-field polynomial ring. -/
theorem polynomial_clear_fraction_bezout {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (P Q : R[X])
    (h : IsCoprime (P.map (algebraMap R K)) (Q.map (algebraMap R K))) :
    ∃ (A B : R[X]) (J : R), J≠0 ∧ A*P+B*Q=C J := by
  obtain ⟨A,B,hAB⟩ := h
  obtain ⟨a,ha,haA⟩ := IsLocalization.integerNormalization_spec R⁰ A
  obtain ⟨b,hb,hbB⟩ := IsLocalization.integerNormalization_spec R⁰ B
  refine ⟨C b * IsLocalization.integerNormalization R⁰ A,
    C a * IsLocalization.integerNormalization R⁰ B,a*b,
    mul_ne_zero (nonZeroDivisors.ne_zero ha) (nonZeroDivisors.ne_zero hb),?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at haA hbB
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,haA,hbB,map_mul]
  have H := congrArg (fun T : K[X] => C (algebraMap R K a) * C (algebraMap R K b) * T) hAB
  rw [mul_one] at H
  linear_combination H

/-- Gauss's lemma produces the fraction-field coprimeness for the
primitive irreducible slice, without requiring the numerator primitive. -/
theorem polynomial_clear_primitive_bezout {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [IsGCDMonoid R] (P Q : R[X])
    (hp : P.IsPrimitive) (hi : Irreducible P) (hn : ¬P∣Q) :
    ∃ (A B : R[X]) (J : R), J≠0 ∧ A*P+B*Q=C J := by
  have Hir : Irreducible (P.map (algebraMap R K)) :=
    (hp.irreducible_iff_irreducible_map_fraction_map).mp hi
  have hnd : ¬P.map (algebraMap R K)∣ Q.map (algebraMap R K) :=
    fun h => hn (hp.dvd_of_fraction_map_dvd_fraction_map h)
  exact polynomial_clear_fraction_bezout P Q ((Hir.isCoprime_or_dvd _).resolve_right hnd)

#print axioms polynomial_clear_primitive_bezout
end KiwiLean.P3a
