import KiwiLean.R400.GoldbergPositiveUnequalCounts
import KiwiLean.R400.GoldbergFourierLengthCertificate
import KiwiLean.R400.GoldbergFourierCertificatesClosed
import KiwiLean.R400.GoldbergMajorantCertificatesClosed

/-!
# The actual radius-39 positive unequal count classification

Discharge exactly the original length, Fourier and majorant checks.
There is no new premise on the conformal marking or its coefficients.
-/
set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.GoldbergPositiveUnequalCounts

open Set Metric unitInterval
open LambdaWordMonodromy GoldbergPullback GoldbergMarkedFactorization
open GoldbergConnectedTraceTen GoldbergMarkingOrientation RadialStarOriginalDispatch
open TraceTenChartConjugation IntervalReplay FourierCheck

theorem original_positive_unequal_counts_one_and_two
    (f : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ f (ball 0 39)) (marks : Finset ℂ)
    (marksExactly : ∀ a, a ∈ marks ↔ a ∈ ball (0 : ℂ) 39 ∧ (f a = 0 ∨ f a = 1))
    (unitMarks : ∀ a ∈ marks, ‖a‖ ≤ 1)
    (zeroPositive : 0 < ∑ a ∈ marks, goldbergZeroMultiplicity f a)
    (onePositive : 0 < ∑ a ∈ marks, goldbergOneMultiplicity f a)
    (different : (∑ a ∈ marks, goldbergZeroMultiplicity f a) ≠
      (∑ a ∈ marks, goldbergOneMultiplicity f a)) :
    let N₀ := ∑ a ∈ marks, goldbergZeroMultiplicity f a
    let N₁ := ∑ a ∈ marks, goldbergOneMultiplicity f a
    (N₀ = 1 ∧ N₁ = 2) ∨ (N₀ = 2 ∧ N₁ = 1) :=
  original_positive_unequal_counts_one_and_two_of_acceptances
    GoldbergFourierCertificates.originalLengthBracket GoldbergFourierCertificates.accepted
    GoldbergMajorantCertificates.accepted f analytic marks marksExactly unitMarks
    zeroPositive onePositive different

end KiwiLean.R400.GoldbergPositiveUnequalCounts

#print axioms KiwiLean.R400.GoldbergPositiveUnequalCounts.original_positive_unequal_counts_one_and_two
