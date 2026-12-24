import KiwiLean.R402.GradedSocleTrace
import KiwiLean.R402.FrobeniusTraceLift
import KiwiLean.R402.HomogeneousParameterBasis
import KiwiLean.R402.RelativeHVectorAtDimension

/-!
# H-vector unimodality from intrinsic self-injectivity of a regular fiber

The supplied linear parameters are an actual regular sequence with
finite-dimensional quotient. Its injective dimension zero is an
intrinsic hypothesis about that literal quotient, not a premise about
a selected graded trace. Construct the trace, lift it in the actual
homogeneous polynomial basis, and invoke dimension-normalized
unimodality.

The theorem does not assume or prove that merely calling the original
algebra Gorenstein supplies the hypothesis on this quotient. That
requires the separate regular-sequence change-of-rings theorem.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FiberInjectiveDimensionHVector

open Module PolynomialParameterReduction
open RegularLinearHilbertSeries RegularLinearGradedReduction

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G]

/-- Actual intrinsic self-injectivity of the finite regular fiber is
enough for a homogeneous relative Frobenius functional over the
actual polynomial parameter ring. -/
theorem relative_duality_of_regular_fiber_injectiveDimension_zero
    (generated : ∀ n, G 1 ^ n = G n) (connected : finrank K (G 0) = 1)
    (xs : List A) (linear : ∀ x ∈ xs, x ∈ G 1)
    (regular : RingTheory.Sequence.IsRegular A xs)
    [FiniteDimensional K (A ⧸ Ideal.ofList xs)]
    [CategoryTheory.HasInjectiveDimensionLE
      (ModuleCat.of (A ⧸ Ideal.ofList xs) (A ⧸ Ideal.ofList xs)) 0] :
    ∃ d : ℕ, RelativeParameterDuality G xs d := by
  let : Nontrivial (A ⧸ Ideal.ofList xs) := Ideal.Quotient.nontrivial_iff.mpr (by
    simpa using regular.top_ne_smul.symm)
  let P := MvPolynomial (Fin xs.length) K
  let : Algebra P A := (parameterMap xs).toRingHom.toAlgebra
  obtain ⟨r, b, homogeneous, br, reduces⟩ :=
    HomogeneousParameterBasis.exists_positive_homogeneous_parameter_basis G xs linear
      regular.toIsWeaklyRegular inferInstance inferInstance
  choose w hw using homogeneous
  obtain ⟨d, τ, _, _, support, perfect⟩ :=
    GradedSocleTrace.residue_perfect_of_injectiveDimensionLE_zero G (Ideal.ofList xs)
      connected (ActualGradedQuotient.ofList_homogeneous G xs linear)
  exact ⟨d, FrobeniusTraceLift.relative_duality_of_perfect_special_fiber G generated xs linear d r
    b w hw br reduces τ support perfect⟩

variable [CharZero K] [∀ n, Module.Finite K (G n)]

/-- The genuine dimension-length Hilbert numerator is unimodal and
its actual last nonzero coefficient is one. This uses the true
intrinsic injective-dimension-zero condition on the regular quotient. -/
theorem hvector_unimodal_of_regular_fiber_injectiveDimension_zero
    (generated : ∀ n, G 1 ^ n = G n) (connected : finrank K (G 0) = 1)
    (xs : List A) (linear : ∀ x ∈ xs, x ∈ G 1)
    (regular : RingTheory.Sequence.IsRegular A xs)
    [FiniteDimensional K (A ⧸ Ideal.ofList xs)]
    [CategoryTheory.HasInjectiveDimensionLE
      (ModuleCat.of (A ⧸ Ideal.ofList xs) (A ⧸ Ideal.ofList xs)) 0]
    (embedding : finrank K (G 1) ≤ xs.length + 4) :
    ringKrullDim A = (xs.length : WithBot ℕ∞) ∧
    ∃ d : ℕ,
      let h (n : ℕ) := PowerSeries.coeff n ((1 - PowerSeries.X)^xs.length * hilbertSeries G)
      h d = 1 ∧ (∀ i j, i ≤ j → j ≤ d/2 → h i ≤ h j) ∧
      (∀ i j, d/2 ≤ i → i ≤ j → j ≤ d → h j ≤ h i) ∧
      (∀ n, d < n → h n = 0) := by
  obtain ⟨d, relative⟩ :=
    relative_duality_of_regular_fiber_injectiveDimension_zero G generated connected xs linear regular
  obtain ⟨dimension, shape⟩ :=
    RelativeHVectorAtDimension.hvector_unimodal_of_relative_parameter_duality
      G generated connected xs linear embedding d relative
  obtain ⟨_, _, _, top, _, _⟩ := actual_reduction_has_perfect_pairing G xs d connected relative
  refine ⟨dimension, d, ?_, shape⟩
  dsimp only
  rw [← quotientHilbertSeries_regularLinear G xs linear regular.toIsWeaklyRegular,
    coeff_quotientHilbertSeries, top]
  rfl

end

end KiwiLean.R402.FiberInjectiveDimensionHVector
