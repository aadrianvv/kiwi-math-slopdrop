import KiwiLean.R400.GoldbergPullback
import KiwiLean.R400.LaurentStrictReadout

/-!
# Periodic circle logarithm of the actual normalized Goldberg kernel

At the selected lift cell the checked derivative radius gives |p'|<1
on the whole central line. Compose the genuine winding −t logarithm
of the template with that lift, adding the principal log of 1+p'.
This is exactly the same corrected log used by LaurentStrictReadout;
no arbitrary winding or choice of a separate logarithm is supplied.
-/

set_option autoImplicit false

open Complex Set Metric ENNReal
open scoped Topology

namespace KiwiLean.R400.GoldbergCorrectedCircleLog

open StripFourier LaurentCauchy GoldbergPullback StripDeckPeriod
noncomputable section

/-- Read back the center derivative restriction of the selected
certified cell, with the actual lift supplying its coefficient caps. -/
theorem actual_center_derivative_small (t : ℕ) {ell : ℝ} (h : 0 ≤ ell) (hc : Real.cosh ell = 5)
    {caseOutput : ℕ × ℕ} (caseAccepted : certifyMajorantCase t = .ok caseOutput)
    (φ : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ φ (logStrip sourceHalfWidth))
    (pitch : ∀ w ∈ logStrip sourceHalfWidth, φ (w + (period : ℂ) * I) = φ w + (period : ℂ) * I)
    (target : ∀ w ∈ logStrip sourceHalfWidth, |(φ w).re| < targetHalfWidth ell) :
    ∀ θ : ℝ, ‖deriv (normalizedLiftPerturbation φ) (point 0 θ)‖ < 1 := by
  let offset := liftMeanOffset φ
  let p := normalizedLiftPerturbation φ
  have pos : 0 < sourceHalfWidth := originalWidth_pos
  obtain ⟨pAnalytic, pPeriodic, pZero⟩ := normalizedLiftPerturbation_spec pos φ analytic pitch
  have inside (v : ℂ) (hv : v ∈ logStrip sourceHalfWidth) :
      |(shiftedLift offset p v).re| < targetHalfWidth ell := by
    change |(shiftedLift (liftMeanOffset φ) (normalizedLiftPerturbation φ) v).re| < _
    rw [shiftedLift_normalized]
    exact target v hv
  obtain ⟨k, kFit, lo, hi⟩ := lift_offset_fits_cell h hc offset p pAnalytic pPeriodic pZero inside
  obtain ⟨result, accept, _, _⟩ := certifiedMajorantCase_every_cell caseAccepted k kFit
  obtain ⟨row, rowOK⟩ : ∃ row : PackedMajorantRow, replayMajorantCellRow t k = .ok row := by
    cases r : replayMajorantCellRow t k with
    | error e => simp [replayMajorantCell, r] at accept
    | ok data => exact ⟨data, rfl⟩
  have near (i : ℕ) (_ : i < 16) (s : Bool) :
      actualPSize p (harmonicIndex (i + 1) s) ≤
        boundRat (initialCoefficientCap (shiftLower k) (shiftUpper k) (i + 1) s) :=
    actualP_nearCell h hc offset p pAnalytic pPeriodic pZero inside _ _ lo hi (i + 1)
      (Nat.succ_pos i) s
  have far (i : ℕ) (s : Bool) :
      actualPSize p (harmonicIndex (i + 17) s) ≤
        ENNReal.ofReal (2 * (majorantRatio : ℝ) ^ (i + 17)) :=
    actualP_farCell h hc offset p pAnalytic pPeriodic pZero inside (i + 17) (by omega) s
  have zero : actualPSize p 0 = 0 := by unfold actualPSize; rw [pZero, enorm_zero]
  exact (radii_of_accepted_cell t k row rowOK offset p (actualPSize p) zero
    near far lo hi sourceWidth_gt_checkedWidth pAnalytic pPeriodic (fun _ => le_rfl)).1

/-- This definition is the exact logarithm in the Laurent readout. -/
def actualCircleLog (t : ℕ) (φ H : ℂ → ℂ) : ℂ → ℂ :=
  composedPeriodicLog (liftMeanOffset φ) (normalizedLiftPerturbation φ) H (-(t : ℤ))

theorem circleMap_eq_zCoordinate (θ : ℝ) :
    circleMap 0 (Real.sqrt 39) θ = zCoordinate (logAxis θ) := by
  simp [circleMap, zCoordinate, logAxis]

theorem actualCircleLog_spec (t : ℕ) {ell : ℝ} (φ A H f : ℂ → ℂ)
    (φAnalytic : AnalyticOnNhd ℂ φ (logStrip sourceHalfWidth))
    (φPitch : ∀ w ∈ logStrip sourceHalfWidth, φ (w + (period : ℂ) * I) = φ w + (period : ℂ) * I)
    (φTarget : ∀ w ∈ logStrip sourceHalfWidth, |(φ w).re| < targetHalfWidth ell)
    (HAnalytic : AnalyticOnNhd ℂ H (logStrip (targetHalfWidth ell)))
    (HPeriodic : ∀ w ∈ logStrip (targetHalfWidth ell), H (w + (period : ℂ) * I) = H w)
    (expH : EqOn (fun v => Complex.exp (((-(t : ℤ)) : ℂ) * v + H v)) A
      (logStrip (targetHalfWidth ell)))
    (small : ∀ θ : ℝ, ‖deriv (normalizedLiftPerturbation φ) (point 0 θ)‖ < 1)
    (kernel : ∀ w ∈ logStrip sourceHalfWidth,
      zCoordinate w * logKernel f (zCoordinate w) = A (φ w) * deriv φ w) :
    Continuous (fun θ : ℝ => actualCircleLog t φ H ((θ : ℂ) * I)) ∧
      actualCircleLog t φ H (((2 * Real.pi : ℝ) : ℂ) * I) = actualCircleLog t φ H 0 ∧
      ∀ θ : ℝ, Complex.exp (actualCircleLog t φ H ((θ : ℂ) * I)) =
        Complex.exp ((t : ℂ) * ((θ : ℂ) * I)) *
          (circleMap 0 (Real.sqrt 39) θ * logKernel f (circleMap 0 (Real.sqrt 39) θ)) := by
  let offset := liftMeanOffset φ
  let p := normalizedLiftPerturbation φ
  have pos : 0 < sourceHalfWidth := originalWidth_pos
  obtain ⟨pAnalytic, pPeriodic, _⟩ := normalizedLiftPerturbation_spec pos φ φAnalytic φPitch
  have expH' : EqOn (fun v => Complex.exp ((Int.cast (-(t : ℤ)) : ℂ) * v + H v)) A
      (logStrip (targetHalfWidth ell)) := by simpa only [Int.cast_neg] using expH
  obtain ⟨composedAnalytic, composedPeriodic, composedExp⟩ :=
    composedPeriodicLog_spec offset (-(t : ℤ)) (A := A) (H := H) (p := p)
      HAnalytic HPeriodic expH' pAnalytic pPeriodic
  have liftEq : shiftedLift offset p = φ :=
    funext (shiftedLift_normalized φ)
  have axisInside (θ : ℝ) : logAxis θ ∈ logStrip sourceHalfWidth := by
    simpa [logAxis, logStrip, Complex.mul_re] using pos
  have central (θ : ℝ) :
      logAxis θ ∈ liftLogDomain sourceHalfWidth (targetHalfWidth ell) offset p := by
    refine ⟨axisInside θ, ?_, ?_⟩
    · rw [liftEq]
      exact φTarget _ (axisInside θ)
    · simpa [point, logAxis, p] using small θ
  have c0 : (0 : ℂ) ∈ liftLogDomain sourceHalfWidth (targetHalfWidth ell) offset p := by
    simpa [logAxis] using central 0
  refine ⟨?_, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro θ
    have axisCont : ContinuousAt logAxis θ := by unfold logAxis; fun_prop
    exact (composedAnalytic _ (central θ)).continuousAt.comp axisCont
  · have equality := (composedPeriodic 0 c0).2
    change actualCircleLog t φ H (0 + (((2 * Real.pi : ℝ) : ℂ) * I)) =
      actualCircleLog t φ H 0 at equality
    rwa [zero_add] at equality
  · intro θ
    have circ := composedExp (central θ)
    change Complex.exp (actualCircleLog t φ H (logAxis θ)) =
      Complex.exp (-(Int.cast (-(t : ℤ)) : ℂ) * logAxis θ) * A (shiftedLift offset p (logAxis θ)) *
        deriv (shiftedLift offset p) (logAxis θ) at circ
    rw [liftEq, Int.cast_neg, Int.cast_natCast, neg_neg, mul_assoc, ← kernel _ (axisInside θ)] at circ
    simpa only [circleMap_eq_zCoordinate, logAxis] using circ

end
end KiwiLean.R400.GoldbergCorrectedCircleLog
