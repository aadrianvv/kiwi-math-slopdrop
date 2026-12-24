import KiwiLean.R400.LiftPCellCaps
import KiwiLean.R400.LaurentHBounds

/-! # R400 (5): choose the actual zero-mode-normalized lift perturbation -/

set_option autoImplicit false

open Complex Set MeasureTheory ENNReal
open scoped Interval

namespace KiwiLean.R400.LaurentCauchy

open StripFourier (period coefficient point)

noncomputable section

/-- The original log-lift decomposes into w plus a constant mean plus a
periodic zero-mean perturbation; no choice of phase is postulated. -/
def liftMeanOffset (phi : ℂ → ℂ) : ℂ := coefficient (fun w => phi w - w) 0

def normalizedLiftPerturbation (phi : ℂ → ℂ) (w : ℂ) : ℂ :=
  phi w - w - liftMeanOffset phi

@[simp] theorem shiftedLift_normalized (phi : ℂ → ℂ) (w : ℂ) :
    shiftedLift (liftMeanOffset phi) (normalizedLiftPerturbation phi) w = phi w := by
  unfold shiftedLift normalizedLiftPerturbation
  ring

/-- The normalization preserves the actual lifted map, turns the affine
period law into ordinary period, and removes exactly the zero mode. -/
theorem normalizedLiftPerturbation_spec {a : ℝ} (aPos : 0 < a) (phi : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ phi (logStrip a))
    (pitch : ∀ z ∈ logStrip a, phi (z + (period : ℂ) * Complex.I) =
      phi z + (period : ℂ) * Complex.I) :
    AnalyticOnNhd ℂ (normalizedLiftPerturbation phi) (logStrip a) ∧
    (∀ z ∈ logStrip a, normalizedLiftPerturbation phi (z + (period : ℂ) * Complex.I) =
      normalizedLiftPerturbation phi z) ∧
    coefficient (normalizedLiftPerturbation phi) 0 = 0 := by
  let correction := fun z : ℂ => phi z - z
  let offset := liftMeanOffset phi
  have aOf : AnalyticOnNhd ℂ correction (logStrip a) := fun z hz => (analytic z hz).sub analyticAt_id
  refine ⟨fun z hz => (aOf z hz).sub analyticAt_const, ?_, ?_⟩
  · intro z hz
    unfold normalizedLiftPerturbation
    rw [pitch z hz]
    ring
  · have axisCont : Continuous logAxis := by unfold logAxis; fun_prop
    have inStrip : MapsTo logAxis Set.univ (logStrip a) := by
      intro theta _
      simpa [logAxis, logStrip, Complex.mul_re] using aPos
    have continuousCorr : Continuous (correction ∘ logAxis) :=
      continuousOn_univ.mp (aOf.continuousOn.comp axisCont.continuousOn inStrip)
    have integrable : IntervalIntegrable (correction ∘ logAxis) volume 0 (2 * Real.pi) :=
      continuousCorr.intervalIntegrable _ _
    rw [← logFourierCoeff_eq_stripCoefficient, logFourierCoeff_zero_eq_mean]
    change ((∫ theta in 0..2 * Real.pi, (correction ∘ logAxis) theta - offset) /
      ((2 * Real.pi : ℝ) : ℂ)) = 0
    rw [intervalIntegral.integral_sub integrable intervalIntegrable_const, sub_div]
    have mean : (∫ theta in 0..2 * Real.pi, (correction ∘ logAxis) theta) /
        ((2 * Real.pi : ℝ) : ℂ) = offset := by
      rw [← logFourierCoeff_zero_eq_mean, logFourierCoeff_eq_stripCoefficient]
      rfl
    rw [mean]
    simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) Real.pi_pos).ne'),
      sub_self]

/-- From an actual uniformizing strip lift and the checked D,H data,
select the cell dictated by the lift and run the exact analytic §6
handoff. Neither mode envelopes nor expansions, derivative radii, or a
strip offset are user inputs. The finite cell replays and the analytic
lift/table inputs remain explicit. -/
theorem replayMajorant_from_actual_lift
    (t : ℕ) {ell : ℝ} (ellNonneg : 0 ≤ ell) (ellValue : Real.cosh ell = 5)
    (phi H D : ℂ → ℂ)
    (phiAnalytic : AnalyticOnNhd ℂ phi (logStrip sourceHalfWidth))
    (phiPitch : ∀ z ∈ logStrip sourceHalfWidth, phi (z + (period : ℂ) * Complex.I) =
      phi z + (period : ℂ) * Complex.I)
    (phiTarget : ∀ z ∈ logStrip sourceHalfWidth, |(phi z).re| < targetHalfWidth ell)
    (hAnalytic : AnalyticOnNhd ℂ H (logStrip (targetHalfWidth ell)))
    (hPeriodic : ∀ z ∈ logStrip (targetHalfWidth ell), H (z + (period : ℂ) * Complex.I) = H z)
    (dHolo : DifferentiableOn ℂ D StripFourier.closedStrip)
    (dPeriodic : StripFourier.VerticallyPeriodic D) (pointwise : StripFourier.PointwiseStripBound D)
    (agrees : StripFourier.AgreesWithReplaySamples D t ell)
    (modes : ∀ n : ℤ, n ≠ 0 → coefficient D n = (n : ℂ) * coefficient H n)
    (lengthAccepted : IntervalReplay.checkLengthBracket = .ok true)
    {boxes : List IntervalReplay.Rectangle} (tableAccepted : FourierCheck.checkFourierCase t = .ok boxes)
    (runs : ∀ k < 65, ∃ result : ℚ × ℚ, replayMajorantCell t k = .ok result) :
    let offset := liftMeanOffset phi
    let p := normalizedLiftPerturbation phi
    let rho := ENNReal.ofReal (Real.exp (-sourceHalfWidth))
    let gamma (n : ℕ) := ‖coefficient (composedPeriodicLog offset p H (-(t : ℤ))) n‖ₑ
    ∃ k < 65, ∃ result : ℚ × ℚ, replayMajorantCell t k = .ok result ∧
      rho * gamma 1 ≤ boundRat result.1 ∧
      (∑' i : ℕ, rho ^ (i + 2) * gamma (i + 2)) ≤ boundRat result.2 := by
  intro offset p rho gamma
  have sourcePos : 0 < sourceHalfWidth := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  obtain ⟨pAnalytic, pPeriodic, pZero⟩ := normalizedLiftPerturbation_spec sourcePos phi phiAnalytic phiPitch
  have intoTarget (z : ℂ) (hz : z ∈ logStrip sourceHalfWidth) :
      |(shiftedLift offset p z).re| < targetHalfWidth ell := by
    change |(shiftedLift (liftMeanOffset phi) (normalizedLiftPerturbation phi) z).re| < _
    rw [shiftedLift_normalized]
    exact phiTarget z hz
  obtain ⟨k, kFit, lo, hi⟩ :=
    lift_offset_fits_cell ellNonneg ellValue offset p pAnalytic pPeriodic pZero intoTarget
  obtain ⟨result, accept⟩ := runs k kFit
  refine ⟨k, kFit, result, accept, ?_⟩
  have near (i : ℕ) (_ : i < 16) (s : Bool) :
      actualPSize p (harmonicIndex (i + 1) s) ≤
        boundRat (initialCoefficientCap (shiftLower k) (shiftUpper k) (i + 1) s) :=
    actualP_nearCell ellNonneg ellValue offset p pAnalytic pPeriodic pZero intoTarget _ _
      lo hi (i + 1) (Nat.succ_pos i) s
  have far (i : ℕ) (s : Bool) :
      actualPSize p (harmonicIndex (i + 17) s) ≤
        ENNReal.ofReal (2 * (majorantRatio : ℝ) ^ (i + 17)) :=
    actualP_farCell ellNonneg ellValue offset p pAnalytic pPeriodic pZero intoTarget
      (i + 17) (by omega) s
  have boundRadius : rho ≤ boundRat majorantRatio :=
    ENNReal.ofReal_le_ofReal sourceRadius_lt_majorant.le
  have zer : actualPSize p 0 = 0 := by
    unfold actualPSize
    change ‖coefficient (normalizedLiftPerturbation phi) 0‖ₑ = 0
    rw [pZero, enorm_zero]
  exact replayMajorantCell_sound_of_checked_H t k result accept offset p H (actualPSize p)
    zer near far ellNonneg ellValue lengthAccepted tableAccepted D dHolo dPeriodic pointwise agrees
    modes lo hi sourceWidth_gt_checkedWidth (targetHalfWidth_gt_checkedWidth ellNonneg ellValue)
    pAnalytic hAnalytic pPeriodic hPeriodic (fun _ => le_rfl) boundRadius


end
end KiwiLean.R400.LaurentCauchy
