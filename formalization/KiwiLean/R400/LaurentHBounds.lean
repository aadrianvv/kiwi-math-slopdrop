import KiwiLean.R400.LaurentCell
import KiwiLean.R400.FourierStripHandoff

/-!
# R400 §5–6: the actual H coefficients and the two checked rows

The Fourier-table runner and the cyclic majorant store the same caps
with different signed indices, which are aligned exactly here. Outside
the retained modes, dividing the D coefficient by its signed frequency
gives the original 3000/(|n|·6^|n|) cap.
-/

set_option autoImplicit false

open Complex ENNReal

namespace KiwiLean.R400.LaurentCauchy

noncomputable section

open StripFourier FourierCheck

/-- The nonnegative data used by the majorant are the norms of the
actual, signed Fourier coefficients of H. -/
def actualHSize (H : ℂ → ℂ) (j : ℕ) (s : Bool) : ℝ≥0∞ :=
  ‖coefficient H (harmonicIndex j s)‖ₑ

private theorem harmonic_abs (j : ℕ) (s : Bool) : (harmonicIndex j s).natAbs = j := by
  cases s <;> simp [harmonicIndex]

private theorem harmonic_ne_zero {j : ℕ} (positive : 0 < j) (s : Bool) :
    harmonicIndex j s ≠ 0 := by
  intro eq
  have absZero := congrArg Int.natAbs eq
  simp only [harmonic_abs, Int.natAbs_zero, Nat.ne_of_gt positive] at absZero

/-- The array lookups have the same order for both signs and all
positive indices; this is not an additional numerical inequality. -/
theorem table10_eq_majorant_lookup (t j : ℕ) (positive : 0 < j) (s : Bool) :
    table10Millionths t (harmonicIndex j s) = coefficientMillionths t s j := by
  have sign : (0 : ℤ) < (j : ℤ) := by exact_mod_cast positive
  cases s
  · simp [table10Millionths, coefficientMillionths, harmonicIndex, not_lt_of_ge sign.le]
  · simp [table10Millionths, coefficientMillionths, harmonicIndex, positive]

/-- Feed the literally checked near table into the actual H norms
consumed by the cyclic majorant, without a supplied near-table bound. -/
theorem actualH_nearTable (t : ℕ) {ell : ℝ} (ellNonneg : 0 ≤ ell)
    (ellValue : Real.cosh ell = 5) (lengthAccepted : IntervalReplay.checkLengthBracket = .ok true)
    {results : List IntervalReplay.Rectangle} (accepted : checkFourierCase t = .ok results)
    (D H : ℂ → ℂ) (holo : DifferentiableOn ℂ D closedStrip) (periodic : VerticallyPeriodic D)
    (pointwise : PointwiseStripBound D) (agrees : AgreesWithReplaySamples D t ell)
    (modes : ∀ n : ℤ, n ≠ 0 → coefficient D n = (n : ℂ) * coefficient H n)
    (i : ℕ) (fit : i < 10) (s : Bool) :
    actualHSize H (i + 1) s ≤
      (coefficientMillionths t s (i + 1) : ℝ≥0∞) / (10 ^ 6 : ℝ≥0∞) := by
  let j := i + 1
  let n := harmonicIndex j s
  have positive : 0 < j := Nat.succ_pos i
  have nz : n ≠ 0 := harmonic_ne_zero positive s
  have band : n.natAbs ≤ 10 := by rw [show n.natAbs = j from harmonic_abs j s]; omega
  have relation (m : ℤ) (mNe : m ≠ 0) : coefficient H m = coefficient D m / (m : ℂ) := by
    rw [modes m mNe, mul_div_cancel_left₀ _ (by exact_mod_cast mNe)]
  have checked := table10_of_pointwiseStrip t ellNonneg ellValue lengthAccepted accepted
    D holo periodic pointwise agrees (coefficient H) relation n nz band
  rw [show table10Millionths t n = coefficientMillionths t s j from
    table10_eq_majorant_lookup t j positive s] at checked
  change ‖coefficient H n‖ₑ ≤ (coefficientMillionths t s j : ℝ≥0∞) / (10 ^ 6 : ℝ≥0∞)
  have lifted := ENNReal.ofReal_le_ofReal checked.le
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast] at lifted
  simpa [ofReal_norm] using lifted

/-- The exact far cap follows from the already-checked normalized D
strip estimate, with the absolute value of the signed integer divisor. -/
theorem actualH_farTable (D H : ℂ → ℂ) (holo : DifferentiableOn ℂ D closedStrip)
    (periodic : VerticallyPeriodic D) (pointwise : PointwiseStripBound D)
    (modes : ∀ n : ℤ, n ≠ 0 → coefficient D n = (n : ℂ) * coefficient H n)
    (j : ℕ) (large : 11 ≤ j) (s : Bool) :
    actualHSize H j s ≤ ENNReal.ofReal ((3000 / (j : ℝ)) * (1 / 6 : ℝ) ^ j) := by
  let n := harmonicIndex j s
  have positive : 0 < j := by omega
  have nz : n ≠ 0 := harmonic_ne_zero positive s
  have normN : ‖(n : ℂ)‖ = (j : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, harmonic_abs]
  have checked := coefficient_decay D holo periodic pointwise n
  rw [modes n nz, norm_mul, normN, show n.natAbs = j from harmonic_abs j s] at checked
  have divided : ‖coefficient H n‖ ≤ (3000 / (6 : ℝ) ^ j) / (j : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr positive)).mpr (by simpa only [mul_comm] using checked)
  have form : (3000 / (6 : ℝ) ^ j) / (j : ℝ) = (3000 / (j : ℝ)) * (1 / 6 : ℝ) ^ j := by
    rw [one_div, inv_pow]
    ring
  rw [form] at divided
  change ‖coefficient H n‖ₑ ≤ _
  simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal divided

/-- The accepted original H-check feeds the real analytic H coefficients
into the accepted §6 cell. The near/far array bounds and H pointwise
coefficient caps are now proved from the checked D table and derivative
relation, not caller inputs. -/
theorem replayMajorantCell_sound_of_checked_H
    (t k : ℕ) (result : ℚ × ℚ) (accepted : replayMajorantCell t k = .ok result)
    (offset : ℂ) (p H : ℂ → ℂ) (A : ℤ → ℝ≥0∞)
    (zero : A 0 = 0)
    (near : ∀ i < 16, ∀ s, A (harmonicIndex (i + 1) s) ≤
      boundRat (initialCoefficientCap (shiftLower k) (shiftUpper k) (i + 1) s))
    (far : ∀ i : ℕ, ∀ s, A (harmonicIndex (i + 17) s) ≤
      ENNReal.ofReal (2 * (majorantRatio : ℝ) ^ (i + 17)))
    {ell : ℝ} (ellNonneg : 0 ≤ ell) (ellValue : Real.cosh ell = 5)
    (lengthAccepted : IntervalReplay.checkLengthBracket = .ok true)
    {boxes : List IntervalReplay.Rectangle} (tableAccepted : checkFourierCase t = .ok boxes)
    (D : ℂ → ℂ) (dHolo : DifferentiableOn ℂ D closedStrip) (dPeriodic : VerticallyPeriodic D)
    (pointwise : PointwiseStripBound D) (agrees : AgreesWithReplaySamples D t ell)
    (modes : ∀ n : ℤ, n ≠ 0 → coefficient D n = (n : ℂ) * coefficient H n)
    (lo : (shiftLower k : ℝ) / 1000 ≤ offset.re)
    (hi : offset.re ≤ (shiftUpper k : ℝ) / 1000)
    {pWidth hWidth : ℝ} (pWider : width < pWidth) (hWider : width < hWidth)
    (pAnalytic : AnalyticOnNhd ℂ p (logStrip pWidth))
    (hAnalytic : AnalyticOnNhd ℂ H (logStrip hWidth))
    (pPeriodic : ∀ z ∈ logStrip pWidth, p (z + (period : ℂ) * Complex.I) = p z)
    (hPeriodic : ∀ z ∈ logStrip hWidth, H (z + (period : ℂ) * Complex.I) = H z)
    (aBound : ∀ n, ‖coefficient p n‖ₑ ≤ A n)
    {rho : ℝ≥0∞} (radius : rho ≤ boundRat majorantRatio) :
    let gamma (n : ℕ) := ‖coefficient (composedPeriodicLog offset p H (-(t : ℤ))) n‖ₑ
    rho * gamma 1 ≤ boundRat result.1 ∧
      (∑' i : ℕ, rho ^ (i + 2) * gamma (i + 2)) ≤ boundRat result.2 :=
  replayMajorantCell_sound_of_certifiedAnalytic t k result accepted offset p H A (actualHSize H)
    zero near far
    (actualH_nearTable t ellNonneg ellValue lengthAccepted tableAccepted D H dHolo dPeriodic
      pointwise agrees modes)
    (actualH_farTable D H dHolo dPeriodic pointwise modes)
    lo hi pWider hWider pAnalytic hAnalytic pPeriodic hPeriodic aBound (fun _ _ _ => le_rfl) radius

end
end KiwiLean.R400.LaurentCauchy
