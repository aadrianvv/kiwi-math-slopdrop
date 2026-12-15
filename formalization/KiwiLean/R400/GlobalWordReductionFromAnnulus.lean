import KiwiLean.R400.AnnulusMarkedLift
import KiwiLean.R400.GlobalWordReductionClosedLength

/-!
# R400 §1: from an actual marked circle to the three surviving words

The true annulus comparison and the actual positive-unequal-count
word-length theorem are used, not postulated. The separate improved
trace-14 estimate is still an explicit input.
-/

set_option autoImplicit false

namespace KiwiLean.R400

open unitInterval BEAnnulus LambdaCompactReduction LambdaMarkedLoops LambdaWordMonodromy StripDeckPeriod

noncomputable section

/-- The chosen strip path is literally the positively traversed
middle circle of the unit outer-radius annulus, under the original map. -/
theorem annulus_center_image_loop {ρ : ℝ} (radiusPos : 0 < ρ) (radiusLT : ρ < 1)
    (f : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ f (unitAnnulus ρ))
    (omits : ∀ z ∈ unitAnnulus ρ, f z ≠ 0 ∧ f z ≠ 1) (u : I) :
    ((stripImageLoop (annulusPullback radiusPos f analytic omits)
        (annulusPullback_turn radiusPos f analytic omits) (annulusBase radiusPos radiusLT) u :
      PuncturedPlane) : ℂ) =
      f ((Real.sqrt ρ : ℂ) * positiveTurn u) := by
  change f (annularCoordinate ρ (0 + verticalStep * ((u : ℝ) : ℂ))) = _
  congr 1
  have center : Complex.exp (((Real.log ρ / 2 : ℝ) : ℂ)) = (Real.sqrt ρ : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_half, Real.exp_log radiusPos]
  have step : verticalStep = 2 * (Real.pi : ℂ) * Complex.I := by
    simp [verticalStep, StripFourier.period]
  rw [annularCoordinate, zero_add, Complex.exp_add, center, positiveTurn, step, mul_comm]

private theorem word_length_at_least_two (word : Word) (positiveA : 0 < exponentA word)
    (positiveB : 0 < exponentB word) : 2 ≤ word.length := by
  cases word with
  | nil => simp [exponentA] at positiveA
  | cons first tail =>
    cases tail with
    | nil => cases first <;> simp [exponentA, exponentB] at positiveA positiveB
    | cons next rest => simp

/-- Read the actual annulus marking, keeping just the distinct improved
estimate as an analytic radius premise. The fixed-count trace-six case
is returned rather than presumed excluded. -/
theorem goldberg_surviving_word_from_annulus_marking
    (word : Word) {ρ : ℝ} (radiusPos : 0 < ρ) (small : ρ ≤ 1 / 39)
    (q : ℕ) (positiveMarks : 0 < q) (reduced : CyclicallyReduced word)
    (positiveA : 0 < exponentA word) (positiveB : 0 < exponentB word)
    (different : exponentA word ≠ exponentB word)
    (f : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ f (unitAnnulus ρ))
    (omits : ∀ z ∈ unitAnnulus ρ, f z ≠ 0 ∧ f z ≠ 1)
    (y : ℝ) (hy : 1 ≤ y) (H : C(I × I, PuncturedPlane))
    (start : ∀ u, H (0, u) = wordLoop y hy word u)
    (finish : ∀ u, (H (1, u) : ℂ) = f ((Real.sqrt ρ : ℂ) * positiveTurn u))
    (closed : ∀ s, H (s, 0) = H (s, 1))
    (markCount : q ≤ (exponentA word + exponentB word).toNat)
    (improved : (((exponentA word = 4 ∧ exponentB word = 1) ∨
          (exponentA word = 4 ∧ exponentB word = 3)) ∨
        ((exponentB word = 4 ∧ exponentA word = 1) ∨
          (exponentB word = 4 ∧ exponentA word = 3))) → traceFourteenImprovedRadius q ≤ ρ) :
    ∃ oriented : Word,
      (oriented = word ∨ oriented = switchWordValues word) ∧ GoldbergSurvivingWord oriented := by
  have radiusLT : ρ < 1 := small.trans_lt (by norm_num)
  have length := trace_length_bound_of_positive_unequal_word word reduced positiveA positiveB different
  have two := word_length_at_least_two word positiveA positiveB
  have hyperbolic : 2 < (wordMatrix word).trace.natAbs := by omega
  have annular := traceBEAnnularRadius_le_of_annulus_free_marking radiusPos radiusLT word hyperbolic
    f analytic omits y hy H start
    (fun u => Subtype.ext ((finish u).trans (annulus_center_image_loop radiusPos radiusLT f analytic omits u).symm))
    closed
  exact goldberg_surviving_word_from_radius_estimates word ρ q positiveMarks small reduced positiveA
    positiveB different annular markCount improved

end

end KiwiLean.R400
