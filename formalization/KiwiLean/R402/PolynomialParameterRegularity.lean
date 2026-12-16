module

public import KiwiLean.R402.CanonicalPolynomialRegular
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

/-!
# Actual polynomial parameters are regular in the free presentation

Flat tensoring sends the regular coordinate list in the polynomial
ring to multiplication by those same coordinates on the target.
Change scalars along the actual parameter evaluation homomorphism;
the resulting list is literally the given list of elements.
-/

set_option autoImplicit false

namespace KiwiLean.R402.PolynomialParameterRegularity

open Module RingTheory.Sequence
open CanonicalPolynomialRegular
open scoped TensorProduct

noncomputable section

/-- Images of a weakly regular sequence remain weakly regular in a
flat algebra. The scalar/module identification is the actual
tensor unit equivalence, not a second assumption. -/
theorem weaklyRegular_map_of_flat {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Flat R A] {xs : List R} (regular : IsWeaklyRegular R xs) :
    IsWeaklyRegular A (xs.map (algebraMap R A)) := by
  have tensor : IsWeaklyRegular (R ⊗[R] A) xs :=
    regular.isWeaklyRegular_rTensor (M₂ := A)
  have asScalars : IsWeaklyRegular A xs :=
    ((TensorProduct.lid R A).isWeaklyRegular_congr xs).mp tensor
  exact (isWeaklyRegular_map_algebraMap_iff (R := R) (S := A) (M := A) xs).mpr asScalars

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- This is definitionally the evaluation algebra supplied by
the relative polynomial parameter presentation. -/
abbrev evaluationAlgebra (xs : List A) : Algebra (P K xs.length) A :=
  (MvPolynomial.aeval (R := K) xs.get).toRingHom.toAlgebra

theorem parameters_weaklyRegular_of_flat (xs : List A)
    (flat : let _ : Algebra (P K xs.length) A := evaluationAlgebra (K := K) xs
      Module.Flat (P K xs.length) A) : IsWeaklyRegular A xs := by
  let _ : Algebra (P K xs.length) A := evaluationAlgebra (K := K) xs
  let _ : Module.Flat (P K xs.length) A := flat
  have h := weaklyRegular_map_of_flat (A := A) (variables_weaklyRegular K xs.length)
  have exactParameters : (coordinateList K xs.length).map (algebraMap (P K xs.length) A) = xs := by
    rw [coordinateList,List.map_ofFn]
    calc
      _ = List.ofFn xs.get := by
        apply congrArg List.ofFn
        funext i
        change MvPolynomial.aeval (R := K) xs.get (MvPolynomial.X i) = xs.get i
        exact MvPolynomial.aeval_X _ _
      _ = xs := List.ofFn_get xs
  rwa [exactParameters] at h

/-- The exact free-basis input of the relative parameter source
suffices; no regularity hypothesis on the parameter list remains. -/
theorem parameters_weaklyRegular_of_basis {ι : Type*} (xs : List A)
    (basis : let _ : Algebra (P K xs.length) A := evaluationAlgebra (K := K) xs
      Basis ι (P K xs.length) A) : IsWeaklyRegular A xs := by
  let _ : Algebra (P K xs.length) A := evaluationAlgebra (K := K) xs
  let _ : Module.Free (P K xs.length) A := Module.Free.of_basis basis
  exact parameters_weaklyRegular_of_flat (K := K) xs inferInstance

end

end KiwiLean.R402.PolynomialParameterRegularity
