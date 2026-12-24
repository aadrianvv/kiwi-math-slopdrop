import KiwiLean.R402.ConditionalGorensteinHVector
import KiwiLean.R402.PolynomialParameterReduction
import KiwiLean.R402.PolynomialParameterRegularity

/-!
# R402 h-vector under an actual homogeneous relative duality

The supplied finite free polynomial parameter presentation itself
makes the given parameter list regular and makes the true quotient
finite. Homogeneous relative duality yields its perfect pairing and
actual socle. The ordinary Artinian theorem therefore controls the
whole numerator without asking separately for regularity, a
Gorenstein Artinian quotient, or a numerical Hilbert-series identity.

This is a conditional presentation theorem: existence of the
finite free relative duality for all positive-dimensional Gorenstein
rings, and identification with the dimension-length numerator in
that generality, are not claimed here.
-/

set_option autoImplicit false

namespace KiwiLean.R402.RelativeParameterUnimodality

open Module
open RegularLinearHilbertSeries PolynomialParameterReduction PolynomialParameterRegularity
open ConditionalGorensteinHVector

noncomputable section

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A) [GradedAlgebra G] [∀ n, Module.Finite K (G n)]

/-- The numerator of the supplied graded algebra is unimodal under
the actual finite free relative parameter duality. Its degree bound
and monotonicity follow for the original series, via the real
parameter quotient. -/
theorem numerator_unimodal_of_relative_parameter_duality
    (generated : ∀ n, G 1 ^ n = G n) (connected : finrank K (G 0) = 1)
    (xs : List A) (linear : ∀ a ∈ xs, a ∈ G 1)
    (embedding : finrank K (G 1) ≤ xs.length + 4) (d : ℕ)
    (relative : RelativeParameterDuality G xs d) :
    let h (n : ℕ) := PowerSeries.coeff n ((1 - PowerSeries.X)^xs.length * hilbertSeries G)
    (∀ i j, i ≤ j → j ≤ d/2 → h i ≤ h j) ∧
    (∀ i j, d/2 ≤ i → i ≤ j → j ≤ d → h j ≤ h i) ∧
    (∀ n, d < n → h n = 0) := by
  have regular : RingTheory.Sequence.IsWeaklyRegular A xs := by
    obtain ⟨_,basis,_,_,_,_⟩ := relative
    exact parameters_weaklyRegular_of_basis (K := K) xs basis
  obtain ⟨trace,finite,_,top,perfect,exhausted⟩ :=
    actual_reduction_has_perfect_pairing G xs d connected relative
  let _ : FiniteDimensional K (A ⧸ Ideal.ofList xs) := finite
  exact numerator_unimodal_of_supplied_regular_reduction G generated connected xs linear regular embedding d
    trace top perfect (exhausted (d+1) (Nat.lt_succ_self d))

end

end KiwiLean.R402.RelativeParameterUnimodality
