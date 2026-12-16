import KiwiLean.R400.PeriodicStripLog

/-!
# R400: the actual periodic logarithm after the shifted lift

Write the lifted map as w + offset + p(w). Its image must lie in the
strip where A has the periodic log part, and ‖p'(w)‖ < 1 makes the
principal logarithm of 1+p'(w) valid. No injectivity of the lifted map is
assumed. This gives the exact analytic function to which the majorant
is subsequently applied, not any of the bounds on its coefficients.
-/

open Complex Set
open scoped Topology

namespace KiwiLean.R400

private noncomputable def liftTurn : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I

/-- The decomposition φ(w)=w+c+iη+p(w), with the constant left explicit. -/
def shiftedLift (offset : ℂ) (p : ℂ → ℂ) (w : ℂ) : ℂ := w + offset + p w

/-- The part of the source strip where the actual composition and the
principal log of the derivative factor are both valid. -/
noncomputable def liftLogDomain (sourceWidth targetWidth : ℝ) (offset : ℂ) (p : ℂ → ℂ) : Set ℂ :=
  {w | w ∈ logStrip sourceWidth ∧ shiftedLift offset p w ∈ logStrip targetWidth ∧ ‖deriv p w‖ < 1}

/-- The log of the winding-corrected lift product; the constant winding
contribution is not discarded. -/
noncomputable def composedPeriodicLog (offset : ℂ) (p H : ℂ → ℂ) (winding : ℤ) (w : ℂ) : ℂ :=
  (winding : ℂ) * (offset + p w) + H (shiftedLift offset p w) + Complex.log (1 + deriv p w)

private theorem sourceStrip_open (width : ℝ) : IsOpen (logStrip width) :=
  isOpen_lt Complex.continuous_re.abs continuous_const

private theorem sourceStrip_shift {width : ℝ} {w : ℂ} (inside : w ∈ logStrip width) :
    w + liftTurn ∈ logStrip width := by
  simpa [logStrip, liftTurn, Complex.add_re, Complex.mul_re] using inside

/-- The exact normalized derivative of the shifted lift. -/
theorem shiftedLift_deriv (offset : ℂ) {p : ℂ → ℂ} {w : ℂ} (analytic : AnalyticAt ℂ p w) :
    deriv (shiftedLift offset p) w = 1 + deriv p w := by
  have left : HasDerivAt (fun z : ℂ => z + offset) 1 w := (hasDerivAt_id w).add_const offset
  exact (left.add analytic.differentiableAt.hasDerivAt).deriv

private theorem derivativeFactor_slitPlane {x : ℂ} (close : ‖x‖ < 1) :
    (1 + x : ℂ) ∈ Complex.slitPlane := by
  have lower := (abs_le.1 (Complex.abs_re_le_norm x)).1
  apply Complex.mem_slitPlane_iff.2
  left
  simp only [Complex.add_re, Complex.one_re]
  linarith

/-- Local derivative nonvanishing, not a claim of global univalence. -/
theorem shiftedLift_deriv_ne_zero (offset : ℂ) {p : ℂ → ℂ} {w : ℂ}
    (analytic : AnalyticAt ℂ p w) (close : ‖deriv p w‖ < 1) :
    deriv (shiftedLift offset p) w ≠ 0 := by
  rw [shiftedLift_deriv offset analytic]
  exact Complex.slitPlane_ne_zero (derivativeFactor_slitPlane close)

private theorem periodic_deriv_on_source {width : ℝ} {p : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ p (logStrip width))
    (periodic : ∀ w ∈ logStrip width, p (w + liftTurn) = p w) {w : ℂ}
    (inside : w ∈ logStrip width) : deriv p (w + liftTurn) = deriv p w := by
  have atNext : HasDerivAt p (deriv p (w + liftTurn)) (w + liftTurn) :=
    (analytic _ (sourceStrip_shift inside)).differentiableAt.hasDerivAt
  have locally : p =ᶠ[𝓝 w] fun u => p (u + liftTurn) := by
    filter_upwards [(sourceStrip_open width).mem_nhds inside] with u hu
    exact (periodic u hu).symm
  exact ((atNext.comp_add_const w liftTurn).congr_of_eventuallyEq locally).deriv.symm

/-- Pointwise exponentiation: the three retained log terms recover the
exact product A(φ(w))·φ'(w) after removing exp(winding*w). -/
theorem exp_composedPeriodicLog_at (offset : ℂ) (winding : ℤ)
    {A H p : ℂ → ℂ} {w : ℂ} (pAnalytic : AnalyticAt ℂ p w) (close : ‖deriv p w‖ < 1)
    (represents : Complex.exp ((winding : ℂ) * shiftedLift offset p w + H (shiftedLift offset p w)) =
      A (shiftedLift offset p w)) :
    Complex.exp (composedPeriodicLog offset p H winding w) =
      Complex.exp (-(winding : ℂ) * w) * A (shiftedLift offset p w) * deriv (shiftedLift offset p) w := by
  have derivativeNe : 1 + deriv p w ≠ 0 :=
    Complex.slitPlane_ne_zero (derivativeFactor_slitPlane close)
  rw [composedPeriodicLog, Complex.exp_add, Complex.exp_log derivativeNe, shiftedLift_deriv offset pAnalytic]
  have cancellation :
      (winding : ℂ) * (offset + p w) + H (shiftedLift offset p w) =
        -(winding : ℂ) * w + ((winding : ℂ) * shiftedLift offset p w + H (shiftedLift offset p w)) := by
    simp only [shiftedLift]
    ring
  rw [cancellation, Complex.exp_add, represents]

/-- With source winding -t the corrected product is exactly Z^t times
the lifted logarithmic derivative product, Z = exp(w). -/
theorem exp_composedPeriodicLog_neg_winding_at (offset : ℂ) (t : ℕ)
    {A H p : ℂ → ℂ} {w : ℂ} (pAnalytic : AnalyticAt ℂ p w) (close : ‖deriv p w‖ < 1)
    (represents : Complex.exp (((-(t : ℤ)) : ℂ) * shiftedLift offset p w + H (shiftedLift offset p w)) =
      A (shiftedLift offset p w)) :
    Complex.exp (composedPeriodicLog offset p H (-(t : ℤ)) w) =
      (Complex.exp w) ^ t * A (shiftedLift offset p w) * deriv (shiftedLift offset p) w := by
  let winding : ℤ := -(t : ℤ)
  have represents' : Complex.exp ((winding : ℂ) * shiftedLift offset p w + H (shiftedLift offset p w)) =
      A (shiftedLift offset p w) := by
    simpa only [winding, Int.cast_neg, Int.cast_natCast] using represents
  simpa only [winding, Int.cast_neg, Int.cast_natCast, neg_neg, Complex.exp_nat_mul] using
    exp_composedPeriodicLog_at offset winding pAnalytic close represents'

/-- Analyticity and period stability of the actual corrected logarithm.
The derivative-bound region itself is stable under vertical translation.
There is no assumption that the displayed function extends to its boundary. -/
theorem composedPeriodicLog_spec {sourceWidth targetWidth : ℝ} (offset : ℂ)
    (winding : ℤ) {A H p : ℂ → ℂ}
    (HAnalytic : AnalyticOnNhd ℂ H (logStrip targetWidth))
    (HPeriodic : ∀ v ∈ logStrip targetWidth, H (v + liftTurn) = H v)
    (represents : EqOn (fun v => Complex.exp ((winding : ℂ) * v + H v)) A (logStrip targetWidth))
    (pAnalytic : AnalyticOnNhd ℂ p (logStrip sourceWidth))
    (pPeriodic : ∀ w ∈ logStrip sourceWidth, p (w + liftTurn) = p w) :
    AnalyticOnNhd ℂ (composedPeriodicLog offset p H winding) (liftLogDomain sourceWidth targetWidth offset p) ∧
      (∀ w ∈ liftLogDomain sourceWidth targetWidth offset p,
        w + liftTurn ∈ liftLogDomain sourceWidth targetWidth offset p ∧
          composedPeriodicLog offset p H winding (w + liftTurn) = composedPeriodicLog offset p H winding w) ∧
      EqOn (fun w => Complex.exp (composedPeriodicLog offset p H winding w))
        (fun w => Complex.exp (-(winding : ℂ) * w) * A (shiftedLift offset p w) * deriv (shiftedLift offset p) w)
        (liftLogDomain sourceWidth targetWidth offset p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨inside, imageInside, close⟩ := hw
    have hp := pAnalytic w inside
    have lifted : AnalyticAt ℂ (shiftedLift offset p) w :=
      (analyticAt_id.add analyticAt_const).add hp
    have Hlift : AnalyticAt ℂ (H ∘ shiftedLift offset p) w :=
      (HAnalytic _ imageInside).comp lifted
    have term : AnalyticAt ℂ (fun z => (winding : ℂ) * (offset + p z)) w :=
      analyticAt_const.mul (analyticAt_const.add hp)
    have logTerm : AnalyticAt ℂ (fun z => Complex.log (1 + deriv p z)) w :=
      (analyticAt_const.add hp.deriv).clog (derivativeFactor_slitPlane close)
    exact (term.add Hlift).add logTerm
  · intro w hw
    obtain ⟨inside, imageInside, close⟩ := hw
    have translate : shiftedLift offset p (w + liftTurn) = shiftedLift offset p w + liftTurn := by
      simp only [shiftedLift, pPeriodic w inside]
      ring
    have sameDerivative := periodic_deriv_on_source pAnalytic pPeriodic inside
    refine ⟨⟨sourceStrip_shift inside, ?_, ?_⟩, ?_⟩
    · rw [translate]
      exact sourceStrip_shift imageInside
    · rwa [sameDerivative]
    · simp only [composedPeriodicLog, pPeriodic w inside, translate, HPeriodic _ imageInside, sameDerivative]
  · intro w hw
    exact exp_composedPeriodicLog_at offset winding (pAnalytic _ hw.1) hw.2.2 (represents hw.2.1)

/-- The same analytic composition now with no supplied H: obtain the
actual periodic log part of A from the strip lifting theorem, and retain
its exact Fourier table identities for the coefficient majorant. -/
theorem exists_composed_periodic_log {sourceWidth targetWidth : ℝ} (targetPositive : 0 < targetWidth)
    (offset : ℂ) {A p : ℂ → ℂ}
    (AAnalytic : AnalyticOnNhd ℂ A (logStrip targetWidth))
    (ANonzero : ∀ v ∈ logStrip targetWidth, A v ≠ 0)
    (APeriodic : ∀ v ∈ logStrip targetWidth, A (v + liftTurn) = A v)
    (pAnalytic : AnalyticOnNhd ℂ p (logStrip sourceWidth))
    (pPeriodic : ∀ w ∈ logStrip sourceWidth, p (w + liftTurn) = p w) :
    ∃ (winding : ℤ) (H : ℂ → ℂ),
      AnalyticOnNhd ℂ (composedPeriodicLog offset p H winding) (liftLogDomain sourceWidth targetWidth offset p) ∧
      (∀ w ∈ liftLogDomain sourceWidth targetWidth offset p,
        w + liftTurn ∈ liftLogDomain sourceWidth targetWidth offset p ∧
          composedPeriodicLog offset p H winding (w + liftTurn) = composedPeriodicLog offset p H winding w) ∧
      EqOn (fun w => Complex.exp (composedPeriodicLog offset p H winding w))
        (fun w => Complex.exp (-(winding : ℂ) * w) * A (shiftedLift offset p w) * deriv (shiftedLift offset p) w)
        (liftLogDomain sourceWidth targetWidth offset p) ∧
      ∀ n : ℤ, StripFourier.coefficient (stripLogDerivative A) n =
        (n : ℂ) * StripFourier.coefficient H n + if n = 0 then (winding : ℂ) else 0 := by
  obtain ⟨winding, H, HAnalytic, HPeriodic, represents, modes⟩ :=
    exists_holomorphic_periodic_log_with_fourier targetPositive AAnalytic ANonzero APeriodic
  obtain ⟨CAnalytic, CPeriodic, CExp⟩ :=
    composedPeriodicLog_spec offset winding HAnalytic HPeriodic represents pAnalytic pPeriodic
  exact ⟨winding, H, CAnalytic, CPeriodic, CExp, modes⟩

end KiwiLean.R400
