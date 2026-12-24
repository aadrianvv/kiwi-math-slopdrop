import KiwiLean.R400.LaurentStrip

/-!
# R400 §6: actual analytic radii from the checked row masses

The successful fixed-cell code already verifies mass caps 0.27 and
0.32. These caps govern the original p and p′, not just numerical
arrays. In particular the expansion can be evaluated at the actual
shifted H argument, and the principal log stays inside its unit disk.
-/

set_option autoImplicit false

open Complex ENNReal
namespace KiwiLean.R400.LaurentCauchy

open StripFourier (period width point coefficient)

noncomputable section

private theorem sums_fold_mass (A : ℤ → ℝ≥0∞) :
    (∑' n : ℤ, A n) = cyclicMass (foldLaurent 20 A) := by
  unfold cyclicMass
  rw [← ENNReal.tsum_fiberwise A (fun n : ℤ => (n : ZMod 20)), tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [_root_.tsum_subtype]
  simp [foldLaurent, Set.indicator]

/-- Read just the two initial mass guards and valid cell range from the
actual successful integer computation. Later exponential checks are not
used to manufacture these conclusions. -/
private theorem accepted_initial_caps (t k : ℕ) (D : PackedMajorantRow)
    (accepted : replayMajorantCellRow t k = .ok D) :
    let rows := initialMajorantRows t (shiftLower k) (shiftUpper k)
    t ≤ 2 ∧ k < 65 ∧ (rowMass rows.1 : ℚ) ≤ (majorantScale : ℚ) * majorantPCap ∧
      (rowMass rows.2.1 : ℚ) ≤ (majorantScale : ℚ) * majorantQCap := by
  let rows := initialMajorantRows t (shiftLower k) (shiftUpper k)
  change guardedMajorantRow t k (shiftLower k) (shiftUpper k) rows.1 rows.2.1 rows.2.2 = .ok D at accepted
  unfold guardedMajorantRow at accepted
  split at accepted
  next bad => contradiction
  next domain =>
    split at accepted
    next bad => contradiction
    next mass =>
      have numeric := not_not.mp mass
      exact ⟨by omega, by omega, numeric.1.le, numeric.2.le⟩

private theorem shift_endpoints (k : ℕ) (fit : k < 65) :
    -323 ≤ shiftLower k ∧ shiftLower k ≤ shiftUpper k ∧ shiftUpper k ≤ 323 := by
  have fitInt : (k : ℤ) < 65 := by exact_mod_cast fit
  simp only [shiftUpper, shiftLower]
  exact ⟨by omega, le_min (by omega) (by omega), min_le_left _ _⟩

/-- Both total unfurled masses are bounded by actual checked guards, not
assumed or taken from a floating-point interpolation. -/
theorem acceptedCell_original_masses (t k : ℕ) (D : PackedMajorantRow)
    (accepted : replayMajorantCellRow t k = .ok D) (A : ℤ → ℝ≥0∞) (zero : A 0 = 0)
    (near : ∀ i < 16, ∀ s, A (harmonicIndex (i + 1) s) ≤
      boundRat (initialCoefficientCap (shiftLower k) (shiftUpper k) (i + 1) s))
    (far : ∀ i : ℕ, ∀ s, A (harmonicIndex (i + 17) s) ≤
      ENNReal.ofReal (2 * (majorantRatio : ℝ) ^ (i + 17))) :
    (∑' n : ℤ, A n) ≤ boundRat majorantPCap ∧
      (∑' n : ℤ, (n.natAbs : ℝ≥0∞) * A n) ≤ boundRat majorantQCap := by
  obtain ⟨small, fit, pGuard, qGuard⟩ := accepted_initial_caps t k D accepted
  obtain ⟨lowerOK, ordered, upperOK⟩ := shift_endpoints k fit
  obtain ⟨pDom, qDom, _⟩ :=
    initialMajorantRows_dom t small _ _ lowerOK ordered upperOK A zero near far
  constructor
  · rw [sums_fold_mass]
    exact cyclicMass_le_of_packed _ _ pDom _ pGuard
  · rw [sums_fold_mass]
    exact cyclicMass_le_of_packed _ _ qDom _ qGuard

/-- The original p′ radius and actual H argument are consequences of
the accepted cell, the original p-coefficient inputs and its strip
regularity. -/
theorem radii_of_accepted_cell (t k : ℕ) (D : PackedMajorantRow)
    (accepted : replayMajorantCellRow t k = .ok D)
    (offset : ℂ) (p : ℂ → ℂ) (A : ℤ → ℝ≥0∞) (zero : A 0 = 0)
    (near : ∀ i < 16, ∀ s, A (harmonicIndex (i + 1) s) ≤
      boundRat (initialCoefficientCap (shiftLower k) (shiftUpper k) (i + 1) s))
    (far : ∀ i : ℕ, ∀ s, A (harmonicIndex (i + 17) s) ≤
      ENNReal.ofReal (2 * (majorantRatio : ℝ) ^ (i + 17)))
    (lo : (shiftLower k : ℝ) / 1000 ≤ offset.re)
    (hi : offset.re ≤ (shiftUpper k : ℝ) / 1000)
    {pWidth : ℝ} (wider : width < pWidth)
    (analytic : AnalyticOnNhd ℂ p (logStrip pWidth))
    (periodic : ∀ z ∈ logStrip pWidth, p (z + (period : ℂ) * Complex.I) = p z)
    (aBound : ∀ n, ‖coefficient p n‖ₑ ≤ A n) :
    (∀ theta : ℝ, ‖deriv p (point 0 theta)‖ < 1) ∧
      (∀ theta : ℝ, |(shiftedLift offset p (point 0 theta)).re| < width) := by
  obtain ⟨pMass, qMass⟩ := acceptedCell_original_masses t k D accepted A zero near far
  obtain ⟨_, fit, _, _⟩ := accepted_initial_caps t k D accepted
  obtain ⟨lowerOK, _, upperOK⟩ := shift_endpoints k fit
  obtain ⟨_, _, pEval, qEval⟩ := liftPerturbation_expansions wider p analytic periodic
  have pActual : mass (coefficient p) ≤ boundRat majorantPCap :=
    (ENNReal.tsum_le_tsum aBound).trans pMass
  have derivBound (n : ℤ) : ‖(n : ℂ) * coefficient p n‖ₑ ≤ (n.natAbs : ℝ≥0∞) * A n := by
    simpa using enorm_linearCancellation_le aBound 0 n
  have qActual : mass (fun n : ℤ => (n : ℂ) * coefficient p n) ≤ boundRat majorantQCap :=
    (ENNReal.tsum_le_tsum derivBound).trans qMass
  constructor
  · intro theta
    have eval := (enorm_value_le (fun n : ℤ => (n : ℂ) * coefficient p n)
      (theta : AddCircle period)).trans qActual
    rw [qEval theta, ← ofReal_norm] at eval
    have realEval : ENNReal.ofReal ‖deriv p (point 0 theta)‖ ≤ ENNReal.ofReal (32 / 100 : ℝ) := by
      simpa [boundRat, majorantQCap] using eval
    exact ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 realEval).trans_lt (by norm_num)
  · intro theta
    have eval := (enorm_value_le (coefficient p) (theta : AddCircle period)).trans pActual
    rw [pEval theta, ← ofReal_norm] at eval
    have realEval : ENNReal.ofReal ‖p (point 0 theta)‖ ≤ ENNReal.ofReal (27 / 100 : ℝ) := by
      simpa [boundRat, majorantPCap] using eval
    have pSmall : ‖p (point 0 theta)‖ ≤ (27 : ℝ) / 100 :=
      (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 realEval
    have lc : (-323 : ℝ) ≤ (shiftLower k : ℝ) := by exact_mod_cast lowerOK
    have hc : (shiftUpper k : ℝ) ≤ 323 := by exact_mod_cast upperOK
    have realOffset : |offset.re| ≤ 323 / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
    have realP := (Complex.abs_re_le_norm (p (point 0 theta))).trans pSmall
    have re : (shiftedLift offset p (point 0 theta)).re = offset.re + (p (point 0 theta)).re := by
      simp [shiftedLift, point, Complex.add_re, Complex.mul_re]
    rw [re]
    exact ((abs_add_le _ _).trans (add_le_add realOffset realP)).trans_lt
      (by norm_num [width])

/-- The accepted exact row supplies both analytic radii as well as the
coefficient charge: given the original coefficient caps and periodic
strip functions, the two weighted quantities of (7) are bounded without
an added expansion, derivative norm, or shifted-argument hypothesis. -/
theorem replayMajorantCell_sound_of_certifiedAnalytic
    (t k : ℕ) (result : ℚ × ℚ) (accepted : replayMajorantCell t k = .ok result)
    (offset : ℂ) (p H : ℂ → ℂ) (A : ℤ → ℝ≥0∞) (Hcap : ℕ → Bool → ℝ≥0∞)
    (zero : A 0 = 0)
    (near : ∀ i < 16, ∀ s, A (harmonicIndex (i + 1) s) ≤
      boundRat (initialCoefficientCap (shiftLower k) (shiftUpper k) (i + 1) s))
    (far : ∀ i : ℕ, ∀ s, A (harmonicIndex (i + 17) s) ≤
      ENNReal.ofReal (2 * (majorantRatio : ℝ) ^ (i + 17)))
    (nearTable : ∀ i < 10, ∀ s,
      Hcap (i + 1) s ≤ (coefficientMillionths t s (i + 1) : ℝ≥0∞) / (10 ^ 6 : ℝ≥0∞))
    (farTable : ∀ n ≥ 11, ∀ s, Hcap n s ≤
      ENNReal.ofReal ((3000 / (n : ℝ)) * (1 / 6 : ℝ) ^ n))
    (lo : (shiftLower k : ℝ) / 1000 ≤ offset.re)
    (hi : offset.re ≤ (shiftUpper k : ℝ) / 1000)
    {pWidth hWidth : ℝ} (pWider : width < pWidth) (hWider : width < hWidth)
    (pAnalytic : AnalyticOnNhd ℂ p (logStrip pWidth))
    (hAnalytic : AnalyticOnNhd ℂ H (logStrip hWidth))
    (pPeriodic : ∀ z ∈ logStrip pWidth, p (z + (period : ℂ) * Complex.I) = p z)
    (hPeriodic : ∀ z ∈ logStrip hWidth, H (z + (period : ℂ) * Complex.I) = H z)
    (aBound : ∀ n, ‖coefficient p n‖ₑ ≤ A n)
    (weight : ∀ j : ℕ, 0 < j → ∀ s : Bool, ‖coefficient H (harmonicIndex j s)‖ₑ ≤ Hcap j s)
    {rho : ℝ≥0∞} (radius : rho ≤ boundRat majorantRatio) :
    let gamma (n : ℕ) := ‖coefficient (composedPeriodicLog offset p H (-(t : ℤ))) n‖ₑ
    rho * gamma 1 ≤ boundRat result.1 ∧
      (∑' i : ℕ, rho ^ (i + 2) * gamma (i + 2)) ≤ boundRat result.2 := by
  have existsRow : ∃ D : PackedMajorantRow, replayMajorantCellRow t k = .ok D := by
    cases row : replayMajorantCellRow t k with
    | error err => simp [replayMajorantCell, row] at accepted
    | ok D => exact ⟨D, rfl⟩
  obtain ⟨D, row⟩ := existsRow
  obtain ⟨smallDerivative, shiftInterior⟩ :=
    radii_of_accepted_cell t k D row offset p A zero near far lo hi pWider pAnalytic pPeriodic aBound
  exact replayMajorantCell_sound_of_periodicAnalytic t k result accepted offset p H A Hcap zero
    near far nearTable farTable lo hi pWider hWider pAnalytic hAnalytic pPeriodic hPeriodic aBound weight
    smallDerivative shiftInterior radius


end
end KiwiLean.R400.LaurentCauchy
