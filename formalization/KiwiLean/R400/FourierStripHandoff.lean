module

public import KiwiLean.R400.FourierStrip
public import KiwiLean.R400.FourierTable10

@[expose] public section

/-!
# R400 §5: feed the analytic strip theorem into the checked table

The earlier numerical table took the convergent sample expansion and
coefficient decay separately. Here both are obtained from one pointwise
hypothesis on the holomorphic strip.
-/

namespace KiwiLean.R400.StripFourier

open Finset FourierCheck

noncomputable section

/-- The match of the source's analytic D with the defining formula used by
the sample evaluator. No assumed Fourier expansion appears in this input. -/
def AgreesWithReplaySamples (D : ℂ → ℂ) (t : ℕ) (ell : ℝ) : Prop :=
  ∀ j ∈ Finset.range 24,
    D (point 0 (fourierSampleAngle24 j)) = sourceSamples t ell j

theorem fourierSamples_of_pointwiseStrip (D : ℂ → ℂ) (t : ℕ) (ell : ℝ)
    (holo : DifferentiableOn ℂ D closedStrip) (periodic : VerticallyPeriodic D)
    (pointwise : PointwiseStripBound D) (agrees : AgreesWithReplaySamples D t ell) :
    FourierSamples24 (sourceSamples t ell) (coefficient D) := by
  intro j hj
  rw [← agrees j hj]
  exact center_hasSum D holo periodic pointwise (fourierSampleAngle24 j)

/-- Table (10) directly from a pointwise holomorphic strip bound. What is
left on the analytic side is the actual pointwise 3000 estimate, the
sample-formula identification, and the relation of the log coefficients
to those of D. -/
theorem table10_of_pointwiseStrip (t : ℕ) {ell : ℝ}
    (ellNonneg : 0 ≤ ell) (ellValue : Real.cosh ell = 5)
    (lengthAccepted : IntervalReplay.checkLengthBracket = .ok true)
    {results : List IntervalReplay.Rectangle} (accepted : checkFourierCase t = .ok results)
    (D : ℂ → ℂ) (holo : DifferentiableOn ℂ D closedStrip) (periodic : VerticallyPeriodic D)
    (pointwise : PointwiseStripBound D) (agrees : AgreesWithReplaySamples D t ell)
    (logarithm : ℤ → ℂ)
    (relation : ∀ n : ℤ, n ≠ 0 → logarithm n = coefficient D n / (n : ℂ))
    (mode : ℤ) (nonzero : mode ≠ 0) (band : mode.natAbs ≤ 10) :
    ‖logarithm mode‖ < (table10Millionths t mode : ℝ) / 10 ^ 6 :=
  table10_of_checkedFourierCase t ellNonneg ellValue lengthAccepted accepted
    (coefficient D) logarithm (fourierSamples_of_pointwiseStrip D t ell holo periodic pointwise agrees)
    (coefficient_decay D holo periodic pointwise) relation mode nonzero band

/-- The same contour and Fourier reconstruction feed the original zero
mode check. Integrality of the zero mode is still handled separately. -/
theorem winding_of_pointwiseStrip (t : ℕ) {ell : ℝ}
    (ellNonneg : 0 ≤ ell) (ellValue : Real.cosh ell = 5)
    (lengthAccepted : IntervalReplay.checkLengthBracket = .ok true)
    {results : List IntervalReplay.Rectangle} (accepted : checkFourierCase t = .ok results)
    (D : ℂ → ℂ) (holo : DifferentiableOn ℂ D closedStrip) (periodic : VerticallyPeriodic D)
    (pointwise : PointwiseStripBound D) (agrees : AgreesWithReplaySamples D t ell)
    (winding : ℤ) (integerMode : coefficient D 0 = (winding : ℂ)) :
    winding = -(t : ℤ) :=
  winding_of_checkedFourierCase t ellNonneg ellValue lengthAccepted accepted (coefficient D)
    (fourierSamples_of_pointwiseStrip D t ell holo periodic pointwise agrees)
    (coefficient_decay D holo periodic pointwise) winding integerMode

end
end KiwiLean.R400.StripFourier
