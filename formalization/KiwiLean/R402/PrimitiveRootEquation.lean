module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Separable

@[expose] public section

/-!
# Actual primitive equation of a generic irreducible root

Clear denominators of the irreducible polynomial over the fraction
field, then remove content in the coefficient domain. The result
is a primitive polynomial whose fraction image is the original
equation up to an explicit nonzero scalar. Gauss divisibility
now identifies the kernel of evaluation at the actual adjoined
generic root with the principal ideal of this primitive equation.
-/

namespace KiwiLean.R402.PrimitiveRootEquation

open scoped nonZeroDivisors Polynomial
open Polynomial

noncomputable section

variable {R F : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
  [Field F] [Algebra R F] [IsFractionRing R F]

/-- Clearing finite denominators and dividing out content. -/
def primitiveNumerator (g : F[X]) : R[X] :=
  (IsLocalization.integerNormalization (nonZeroDivisors R) g).primPart

omit [IsDomain R] in
theorem numerator_primitive (g : F[X]) : (primitiveNumerator (R:=R) g).IsPrimitive :=
  Polynomial.isPrimitive_primPart _

theorem numerator_nonzero (g : F[X]) : primitiveNumerator (R:=R) g ≠ 0 :=
  (numerator_primitive (R:=R) g).ne_zero

/-- The exact comparison includes a nonzero field scalar, since the
primitive equation need not be monic over the coefficient ring. -/
theorem numerator_map (g : F[X]) (nonzero : g ≠ 0) :
    ∃ u : F, u ≠ 0 ∧
      (primitiveNumerator (R:=R) g).map (algebraMap R F) = C u * g := by
  let n := IsLocalization.integerNormalization (nonZeroDivisors R) g
  obtain ⟨s, hs, cleared⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) g
  have snonzero : algebraMap R F s ≠ 0 :=
    by simpa only [map_zero] using (IsFractionRing.injective R F).ne (nonZeroDivisors.ne_zero hs)
  have nnonzero : n ≠ 0 := by
    intro zero
    exact nonzero (IsFractionRing.integerNormalization_eq_zero_iff.mp zero)
  have cnonzero : algebraMap R F n.content ≠ 0 :=
    by simpa only [map_zero] using (IsFractionRing.injective R F).ne (content_eq_zero_iff.not.mpr nnonzero)
  have comparison : C (algebraMap R F n.content) *
      (primitiveNumerator (R:=R) g).map (algebraMap R F) = C (algebraMap R F s) * g := by
    calc
      _ = n.map (algebraMap R F) := by
        change C (algebraMap R F n.content) * n.primPart.map (algebraMap R F) = _
        rw [← Polynomial.map_C, ← Polynomial.map_mul, ← n.eq_C_content_mul_primPart]
      _ = _ := by
        change (IsLocalization.integerNormalization (nonZeroDivisors R) g).map (algebraMap R F) = _
        rw [cleared, ← IsScalarTower.algebraMap_smul F, Polynomial.smul_eq_C_mul]
  refine ⟨(algebraMap R F n.content)⁻¹ * algebraMap R F s,
    mul_ne_zero (inv_ne_zero cnonzero) snonzero, ?_⟩
  calc
    (primitiveNumerator (R:=R) g).map (algebraMap R F) =
      C (algebraMap R F n.content)⁻¹ * (C (algebraMap R F n.content) *
        (primitiveNumerator (R:=R) g).map (algebraMap R F)) := by
          rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ cnonzero, Polynomial.C_1, one_mul]
    _ = _ := by rw [comparison, ← mul_assoc, ← Polynomial.C_mul]

/-- Evaluation at the generic root in its actual quotient field
when `g` is irreducible. The map is defined even before that fact. -/
def genericEval (g : F[X]) : R[X] →+* AdjoinRoot g :=
  (AdjoinRoot.mk g).comp (Polynomial.mapRingHom (algebraMap R F))

theorem generic_eval_kernel (g : F[X]) (nonzero : g ≠ 0) (v : R[X]) :
    genericEval g v = 0 ↔ primitiveNumerator (R:=R) g ∣ v := by
  obtain ⟨u, hu, comparison⟩ := numerator_map (R:=R) g nonzero
  change AdjoinRoot.mk g (v.map (algebraMap R F)) = 0 ↔ _
  rw [AdjoinRoot.mk_eq_zero,
    (numerator_primitive (R:=R) g).dvd_iff_fraction_map_dvd_fraction_map F,
    comparison, Polynomial.C_mul_dvd hu]

/-- At the actual generic residue root the primitive equation also
has a nonzero root derivative. This only uses separability of the
chosen generic factor, not separability of the powered equation. -/
theorem generic_eval_derivative_ne_zero (g : F[X]) [Fact (Irreducible g)] (separable : g.Separable) :
    genericEval g (primitiveNumerator (R:=R) g).derivative ≠ 0 := by
  obtain ⟨u, hu, comparison⟩ := numerator_map (R:=R) g
    (Fact.out : Irreducible g).ne_zero
  have nonzero : AdjoinRoot.mk g g.derivative ≠ 0 := by
    rw [← AdjoinRoot.aeval_eq]
    apply separable.aeval_derivative_ne_zero
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have unonzero : AdjoinRoot.mk g (C u) ≠ 0 := by
    change AdjoinRoot.of g u ≠ 0
    exact (_root_.map_ne_zero (AdjoinRoot.of g)).mpr hu
  change AdjoinRoot.mk g ((primitiveNumerator (R:=R) g).derivative.map (algebraMap R F)) ≠ 0
  rw [← Polynomial.derivative_map, comparison, Polynomial.derivative_C_mul, map_mul]
  exact mul_ne_zero unonzero nonzero

end

end KiwiLean.R402.PrimitiveRootEquation
