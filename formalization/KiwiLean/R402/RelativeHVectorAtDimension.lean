import KiwiLean.R402.RelativeParameterUnimodality
import KiwiLean.R402.IntegralParameterDimension

/-!
# The dimension-normalized numerator in the relative presentation

The number of actual finite free polynomial parameters equals the
Krull dimension of the presented algebra. Hence the unimodality
statement concerns its genuine Hilbert numerator, not a formal
difference series with a possibly wrong exponent. Relative duality
of the supplied presentation remains the explicit hypothesis.
-/

set_option autoImplicit false

namespace KiwiLean.R402.RelativeHVectorAtDimension

open Module
open RegularLinearHilbertSeries PolynomialParameterReduction
open RelativeParameterUnimodality IntegralParameterDimension

noncomputable section

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G] [∀ n, Module.Finite K (G n)]

/-- The exact dimension and unimodal finite numerator for the
given relative presentation. No general existence of such a
presentation for all Gorenstein rings is asserted. -/
theorem hvector_unimodal_of_relative_parameter_duality
    (generated : ∀ n, G 1 ^ n = G n) (connected : finrank K (G 0) = 1)
    (xs : List A) (linear : ∀ a ∈ xs, a ∈ G 1)
    (embedding : finrank K (G 1) ≤ xs.length + 4) (d : ℕ)
    (relative : RelativeParameterDuality G xs d) :
    ringKrullDim A = (xs.length : WithBot ℕ∞) ∧
    (let h (n : ℕ) := PowerSeries.coeff n ((1 - PowerSeries.X)^xs.length * hilbertSeries G);
      (∀ i j, i ≤ j → j ≤ d/2 → h i ≤ h j) ∧
      (∀ i j, d/2 ≤ i → i ≤ j → j ≤ d → h j ≤ h i) ∧
      (∀ n, d < n → h n = 0)) := by
  refine ⟨?_,numerator_unimodal_of_relative_parameter_duality G generated connected xs linear embedding d relative⟩
  obtain ⟨_,basis,_,_,_,_⟩ := relative
  exact ringKrullDim_eq_length_of_parameter_basis (K := K) xs basis

end

end KiwiLean.R402.RelativeHVectorAtDimension
