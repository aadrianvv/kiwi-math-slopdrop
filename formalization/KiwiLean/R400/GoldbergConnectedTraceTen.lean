import KiwiLean.R400.GoldbergMarkedFactorization
import KiwiLean.R400.GoldbergTemplateLog
import KiwiLean.R400.GoldbergCorrectedCircleLog
import KiwiLean.R400.GoldbergTraceTenWithStripBounds
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Connected exclusion of the two marked Goldberg trace-ten cases

Input: the original scaled holomorphic f, its exact zero/one fiber
counts and unit-disk localization, and the actual image circle's
free word marking. The geometric lift, winding −t, A/D/H, the
corrected angular logarithm, and inequalities (7) are consequences
of the checked modules, not assumptions. The exact executable
certificate acceptances are retained as explicit hypotheses.
-/

set_option autoImplicit false

open Set Complex Metric ENNReal unitInterval
open scoped Topology

namespace KiwiLean.R400.GoldbergConnectedTraceTen

open StripFourier LaurentCauchy IntervalReplay FourierCheck
open GoldbergPullback GoldbergMarkedFactorization GoldbergTemplateLog GoldbergCorrectedCircleLog
open LambdaCompactReduction LambdaWordMonodromy TraceTenChartConjugation
noncomputable section

def goldbergCenterRadius : ℝ := Real.sqrt 39

theorem goldbergCenterRadius_above_one : 1 < goldbergCenterRadius :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

theorem radius_inverse_eq_exp : goldbergCenterRadius⁻¹ = Real.exp (-sourceHalfWidth) := by
  unfold goldbergCenterRadius sourceHalfWidth
  rw [Real.exp_neg, Real.exp_half, Real.exp_log (by norm_num : (0 : ℝ) < 39)]

private theorem weighted_norm_eq (C : ℂ → ℂ) (n : ℕ) :
    ‖((goldbergCenterRadius : ℂ)⁻¹) ^ n * coefficient C (n : ℤ)‖ =
      (Real.exp (-sourceHalfWidth)) ^ n * ‖coefficient C (n : ℤ)‖ := by
  have nonnegative : 0 ≤ goldbergCenterRadius := (zero_lt_one.trans goldbergCenterRadius_above_one).le
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg nonnegative, radius_inverse_eq_exp]

/-- Convert the strict extended-nonnegative readout to actual
summability of the real Taylor majorant requested by §4. -/
theorem strip_bounds_to_real (t : ℕ) (C : ℂ → ℂ)
    (first : ENNReal.ofReal (Real.exp (-sourceHalfWidth)) * ‖coefficient C 1‖ₑ <
      boundRat (if t = 1 then (21 : ℚ) / 100 else 54 / 100))
    (tail : (∑' i : ℕ, ENNReal.ofReal (Real.exp (-sourceHalfWidth)) ^ (i + 2) *
      ‖coefficient C ((i + 2 : ℕ) : ℤ)‖ₑ) < boundRat (25 / 1000)) :
    ‖(goldbergCenterRadius : ℂ)⁻¹ * coefficient C 1‖ <
      (if t = 1 then (21 : ℝ) / 100 else 54 / 100) ∧
      ∃ B : ℝ, HasSum (fun i : ℕ =>
        ‖((goldbergCenterRadius : ℂ)⁻¹) ^ (i + 2) * coefficient C ((i + 2 : ℕ) : ℤ)‖) B ∧ B < 1 / 40 := by
  let r := Real.exp (-sourceHalfWidth)
  have rNonnegative : 0 ≤ r := (Real.exp_pos _).le
  have capPos : 0 < (if t = 1 then (21 : ℝ) / 100 else 54 / 100) := by split <;> norm_num
  have first' : ENNReal.ofReal (r * ‖coefficient C 1‖) <
      ENNReal.ofReal (if t = 1 then (21 : ℝ) / 100 else 54 / 100) := by
    rw [ENNReal.ofReal_mul rNonnegative, ofReal_norm]
    by_cases ht : t = 1
    · simpa [boundRat, ht, r] using first
    · simpa [boundRat, ht, r] using first
  constructor
  · have one : ‖(goldbergCenterRadius : ℂ)⁻¹ * coefficient C 1‖ = r * ‖coefficient C 1‖ := by
      simpa only [pow_one, Nat.cast_one, r] using weighted_norm_eq C 1
    rw [one]
    exact (ENNReal.ofReal_lt_ofReal_iff capPos).mp first'
  · let a (i : ℕ) := ‖((goldbergCenterRadius : ℂ)⁻¹) ^ (i + 2) *
      coefficient C ((i + 2 : ℕ) : ℤ)‖
    have identity (i : ℕ) :
        ENNReal.ofReal (a i) =
          ENNReal.ofReal r ^ (i + 2) * ‖coefficient C ((i + 2 : ℕ) : ℤ)‖ₑ := by
      change ENNReal.ofReal ‖((goldbergCenterRadius : ℂ)⁻¹) ^ (i + 2) *
        coefficient C ((i + 2 : ℕ) : ℤ)‖ = _
      rw [weighted_norm_eq, ENNReal.ofReal_mul (pow_nonneg rNonnegative _),
        ENNReal.ofReal_pow rNonnegative, ofReal_norm]
    have weighted : (∑' i : ℕ, ENNReal.ofReal (a i)) < ENNReal.ofReal (1 / 40 : ℝ) := by
      simp_rw [identity]
      have castBound : ((25 / 1000 : ℚ) : ℝ) = (1 / 40 : ℝ) := by norm_num
      unfold boundRat at tail
      rw [castBound] at tail
      exact tail
    have finite : (∑' i : ℕ, ENNReal.ofReal (a i)) ≠ ∞ :=
      (weighted.trans ENNReal.ofReal_lt_top).ne
    have summable : Summable a := by
      have each (i : ℕ) : (ENNReal.ofReal (a i)).toReal = a i :=
        ENNReal.toReal_ofReal (norm_nonneg _)
      simpa only [each] using ENNReal.summable_toReal finite
    refine ⟨∑' i, a i, summable.hasSum, ?_⟩
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 40)).mp
    rwa [ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg _) summable]

theorem omits_of_exact_unit_marks (f : ℂ → ℂ) (marks : Finset ℂ)
    (marksExactly : ∀ a, a ∈ marks ↔ a ∈ ball (0 : ℂ) 39 ∧ (f a = 0 ∨ f a = 1))
    (unitMarks : ∀ a ∈ marks, ‖a‖ ≤ 1) : OmitsOnAnnulus f := by
  intro z lo hi
  have inside : z ∈ ball (0 : ℂ) 39 := by rwa [mem_ball, dist_zero_right]
  exact ⟨fun eq => (not_le_of_gt lo) (unitMarks z ((marksExactly z).mpr ⟨inside, .inl eq⟩)),
    fun eq => (not_le_of_gt lo) (unitMarks z ((marksExactly z).mpr ⟨inside, .inr eq⟩))⟩

/-- Excludes both trace-ten cases using the actual marked holomorphic
function and its free word, with no supplied lift, winding, corrected
logarithm, derivative bounds, or Fourier inequalities. -/
theorem goldberg_trace_ten_excluded_of_exact_marking
    (f : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ f (ball (0 : ℂ) 39))
    (marks : Finset ℂ)
    (marksExactly : ∀ a, a ∈ marks ↔ a ∈ ball (0 : ℂ) 39 ∧ (f a = 0 ∨ f a = 1))
    (unitMarks : ∀ a ∈ marks, ‖a‖ ≤ 1) (t : ℕ)
    (caseCounts :
      (t = 1 ∧ (∑ a ∈ marks, goldbergZeroMultiplicity f a) = 3 ∧
        (∑ a ∈ marks, goldbergOneMultiplicity f a) = 1) ∨
      (t = 2 ∧ (∑ a ∈ marks, goldbergZeroMultiplicity f a) = 2 ∧
        (∑ a ∈ marks, goldbergOneMultiplicity f a) = 3))
    (y : ℝ) (hy : 1 ≤ y) (marking : C(I × I, PuncturedPlane))
    (markStart : ∀ u, marking (0, u) = wordLoop y hy (chosenTraceTenWord t) u)
    (markFinish : ∀ u, marking (1, u) = originalImageLoop f analytic
      (omits_of_exact_unit_marks f marks marksExactly unitMarks) u)
    (markClosed : ∀ s, marking (s, 0) = marking (s, 1))
    (lengthAccepted : checkLengthBracket = .ok true)
    {boxes : List Rectangle} (tableAccepted : checkFourierCase t = .ok boxes)
    {caseOutput : ℕ × ℕ} (caseAccepted : certifyMajorantCase t = .ok caseOutput) : False := by
  let ell := Real.arcosh 5
  have h : 0 ≤ ell := Real.arcosh_nonneg (by norm_num)
  have hc : Real.cosh ell = 5 := Real.cosh_arcosh (by norm_num)
  have avoids := omits_of_exact_unit_marks f marks marksExactly unitMarks
  obtain ⟨φ, φAnalytic, φTarget, φExact⟩ := original_holomorphic_periodic_lift_of_free_marking
    t h hc f analytic avoids y hy marking markStart markFinish markClosed
  have fa : AnalyticOnNhd ℂ φ (logStrip sourceHalfWidth) := φAnalytic
  have fp (w : ℂ) (hw : w ∈ logStrip sourceHalfWidth) :
      φ (w + (period : ℂ) * Complex.I) = φ w + (period : ℂ) * Complex.I := (φExact w hw).2.1
  have ft (w : ℂ) (hw : w ∈ logStrip sourceHalfWidth) :
      |(φ w).re| < targetHalfWidth ell := by
    rw [targetHalfWidth_eq_sourceWidth (StripDeckPeriod.ell_pos h hc)]
    exact φTarget hw
  have fKernel (w : ℂ) (hw : w ∈ logStrip sourceHalfWidth) :
      zCoordinate w * logKernel f (zCoordinate w) = actualA t ell (φ w) * deriv φ w :=
    (φExact w hw).2.2
  obtain ⟨H, ha, hp, expH, dh, dp, amplitude, samples, modes⟩ :=
    exists_actual_template_log t h hc lengthAccepted tableAccepted
  have close := actual_center_derivative_small t h hc caseAccepted φ fa fp ft
  obtain ⟨correctedContin, correctedCloses, correctedExp⟩ :=
    actualCircleLog_spec t φ (actualA t ell) H f fa fp ft ha hp expH close fKernel
  have coefficients := actual_lift_has_weighted_bounds t caseAccepted h hc φ H (actualD t ell)
    fa fp ft ha hp dh dp amplitude samples modes lengthAccepted tableAccepted
  obtain ⟨first, B, tail, tailSmall⟩ :=
    strip_bounds_to_real t (actualCircleLog t φ H) coefficients.1 coefficients.2
  let outer : ℝ := 20
  have rOuter : goldbergCenterRadius < outer := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 20)).mpr (by norm_num)
  have hInside : closedBall (0 : ℂ) outer ⊆ ball (0 : ℂ) 39 := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right]
    exact hz.trans_lt (by norm_num [outer])
  have marksOnOuter (z : ℂ) :
      z ∈ marks ↔ z ∈ closedBall (0 : ℂ) outer ∧ (f z = 0 ∨ f z = 1) := by
    constructor
    · intro hz
      refine ⟨?_, ((marksExactly z).mp hz).2⟩
      rw [mem_closedBall, dist_zero_right]
      exact (unitMarks z hz).trans (by norm_num [outer])
    · intro hz
      exact (marksExactly z).mpr ⟨hInside hz.1, hz.2⟩
  apply goldberg_trace_ten_excluded_with_corrected_log_bounds goldbergCenterRadius_above_one
    rOuter (analytic.mono hInside) marks marksOnOuter unitMarks t correctedContin correctedCloses
    correctedExp _ tail tailSmall
  rcases caseCounts with ⟨ht, hz, ho⟩ | ⟨ht, hz, ho⟩
  · exact Or.inl ⟨ht, hz, ho, by simpa only [ht, ↓reduceIte] using first⟩
  · have cap : (if t = 1 then (21 : ℝ) / 100 else 54 / 100) = 27 / 50 := by norm_num [ht]
    exact Or.inr ⟨ht, hz, ho, cap ▸ first.le⟩

end
end KiwiLean.R400.GoldbergConnectedTraceTen
