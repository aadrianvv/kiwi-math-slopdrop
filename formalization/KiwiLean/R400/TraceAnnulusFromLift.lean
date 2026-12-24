import KiwiLean.R400.HyperbolicDeckCoordinate
import KiwiLean.R400.LambdaWordMonodromy
import KiwiLean.R400.LaurentReadoutFromLift
import KiwiLean.R400.TraceRadiusBounds

/-!
# R400 §1: the annular trace bound from the actual word lift

This is the BE (2.4) comparison. Diagonalize the marked integral Möbius
transformation, compose its sharp strip coordinate with the holomorphic
upper-half-plane lift, and compare real mean margins of the composed lift.
No Schwarz–Pick or annular modulus inequality is assumed.
-/

set_option autoImplicit false

namespace KiwiLean.R400.BEAnnulus

open scoped UpperHalfPlane
open StripFourier (period)
open LambdaWordMonodromy (wordSL wordSL_coe)
open LaurentCauchy

noncomputable section

/-- The half-width of the logarithmic strip for the annulus
`ρ < |z| < 1`; the exponential chart is centered at radius `√ρ`. -/
def sourceHalfWidthOfRadius (ρ : ℝ) : ℝ := -Real.log ρ / 2

/-- Compare centered strip widths without extending the lift to either
vertical boundary. The zero-mode-normalized perturbation has two
nonnegative mean margins, whose offset terms cancel. -/
theorem strip_halfWidth_le_of_holomorphic_turn {a b : ℝ} (aPos : 0 < a)
    (phi : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ phi (logStrip a))
    (turn : ∀ z ∈ logStrip a,
      phi (z + (period : ℂ) * Complex.I) = phi z + (period : ℂ) * Complex.I)
    (inside : ∀ z ∈ logStrip a, |(phi z).re| < b) : a ≤ b := by
  obtain ⟨analyticP, periodicP, zeroP⟩ := normalizedLiftPerturbation_spec aPos phi analytic turn
  obtain ⟨left, right⟩ := actual_lift_meanMargins_nonnegative aPos
    (liftMeanOffset phi) (normalizedLiftPerturbation phi) analyticP periodicP zeroP
    (by simpa only [shiftedLift_normalized] using inside)
  linarith

/-- The precise annular lower bound appearing in the word reduction.
The input is an actual analytic upper-half-plane lift with the marked
`wordSL` endpoint at every turn, not a hyperbolic-length inequality. -/
theorem traceBEAnnularRadius_le_of_marked_upper_lift {ρ : ℝ}
    (radiusPos : 0 < ρ) (radiusLT : ρ < 1) (word : Word)
    (hyperbolic : 2 < (wordMatrix word).trace.natAbs)
    (tau : ℂ → ℂ) (analyticTau : AnalyticOnNhd ℂ tau (logStrip (sourceHalfWidthOfRadius ρ)))
    (upper : ∀ z ∈ logStrip (sourceHalfWidthOfRadius ρ), 0 < (tau z).im)
    (turn : ∀ (z : ℂ) (hz : z ∈ logStrip (sourceHalfWidthOfRadius ρ)),
      tau (z + (period : ℂ) * Complex.I) =
        ((wordSL word • (⟨tau z, upper z hz⟩ : ℍ) : ℍ) : ℂ)) :
    traceBEAnnularRadius (wordMatrix word).trace.natAbs ≤ ρ := by
  let a := sourceHalfWidthOfRadius ρ
  let ell := Real.arcosh (((wordMatrix word).trace.natAbs : ℝ) / 2)
  have aPos : 0 < a :=
    div_pos (neg_pos.mpr (Real.log_neg radiusPos radiusLT)) (by norm_num)
  have magGT : (2 : ℝ) < (wordMatrix word).trace.natAbs := by exact_mod_cast hyperbolic
  have ellPos : 0 < ell :=
    Real.arcosh_pos (by linarith : 1 < ((wordMatrix word).trace.natAbs : ℝ) / 2)
  obtain ⟨coordinate, analyticCoord, insideCoord, turnCoord⟩ :=
    int_deck_has_strip_coordinate (wordSL word) (by simpa only [wordSL_coe] using hyperbolic)
  let phi := fun z : ℂ => coordinate (tau z)
  have phiAnalytic : AnalyticOnNhd ℂ phi (logStrip a) := by
    intro z hz
    exact (analyticCoord (tau z) (upper z hz)).comp (analyticTau z hz)
  have phiTurn : ∀ z ∈ logStrip a,
      phi (z + (period : ℂ) * Complex.I) = phi z + (period : ℂ) * Complex.I := by
    intro z hz
    dsimp only [phi]
    rw [turn z hz]
    simpa [period] using turnCoord (⟨tau z, upper z hz⟩ : ℍ)
  have phiInside : ∀ z ∈ logStrip a, |(phi z).re| < Real.pi ^ 2 / (2 * ell) := by
    intro z hz
    simpa only [wordSL_coe] using insideCoord (⟨tau z, upper z hz⟩ : ℍ)
  have widths : a ≤ Real.pi ^ 2 / (2 * ell) :=
    strip_halfWidth_le_of_holomorphic_turn aPos phi phiAnalytic phiTurn phiInside
  have doubleWidth : 2 * (Real.pi ^ 2 / (2 * ell)) = Real.pi ^ 2 / ell := by
    field_simp
  have logLower : -(Real.pi ^ 2 / ell) ≤ Real.log ρ := by
    dsimp only [a, sourceHalfWidthOfRadius] at widths
    linarith
  change Real.exp (-(Real.pi ^ 2 / ell)) ≤ ρ
  rw [← Real.exp_log radiusPos]
  exact Real.exp_le_exp.mpr logLower

end

end KiwiLean.R400.BEAnnulus
