import KiwiLean.R400.LiftFourierModeBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # R400 (5): exact real constants for the input cell -/

set_option autoImplicit false

namespace KiwiLean.R400.LaurentCauchy

noncomputable section

/-- The actual two half-widths from the logarithmic lift. -/
def sourceHalfWidth : ℝ := Real.log 39 / 2

def targetHalfWidth (ell : ℝ) : ℝ := Real.pi / (2 * (ell / Real.pi))

set_option maxRecDepth 2048 in
private theorem sourceHalfWidth_lower : (1831 : ℝ) / 1000 < sourceHalfWidth := by
  have expLT : expUpperRational (3662 / 1000) < (39 : ℚ) := by
    unfold expUpperRational
    decide +kernel
  have bound := expUpperRational_sound (x := 3662 / 1000) (by norm_num)
  have expSmall : Real.exp (3662 / 1000 : ℝ) < 39 := by
    have exactArg : (((3662 / 1000 : ℚ) : ℝ)) = (3662 / 1000 : ℝ) := by norm_num
    rw [exactArg] at bound
    exact bound.trans_lt (by exact_mod_cast expLT)
  have logLower : (3662 / 1000 : ℝ) < Real.log 39 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr expSmall
  unfold sourceHalfWidth
  linarith

set_option maxRecDepth 2048 in
private theorem length_lower {ell : ℝ} (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5) :
    (2292 : ℝ) / 1000 < ell := by
  have expLT : (expUpperRational (2292 / 1000) + expUpperRational (-(2292 / 1000))) / 2 < (5 : ℚ) := by
    unfold expUpperRational
    decide +kernel
  have bplus := expUpperRational_sound (x := 2292 / 1000) (by norm_num)
  have bminus := expUpperRational_sound (x := -(2292 / 1000)) (by norm_num)
  have realPlus : Real.exp (2292 / 1000 : ℝ) ≤ (expUpperRational (2292 / 1000) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using bplus
  have realMinus : Real.exp (-(2292 / 1000 : ℝ)) ≤
      (expUpperRational (-(2292 / 1000)) : ℝ) := by
    simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] using bminus
  have realLT : ((expUpperRational (2292 / 1000) : ℝ) +
        (expUpperRational (-(2292 / 1000)) : ℝ)) / 2 < 5 := by exact_mod_cast expLT
  have lt : Real.cosh (2292 / 1000 : ℝ) < 5 := by rw [Real.cosh_eq]; linarith
  rw [← value, Real.cosh_lt_cosh, abs_of_nonneg (by norm_num), abs_of_nonneg nonneg] at lt
  exact lt

/-- Certified upper bound for the difference b-a used in the cell. -/
theorem target_minus_source_lt {ell : ℝ} (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5) :
    targetHalfWidth ell - sourceHalfWidth < (323 : ℝ) / 1000 := by
  have ellLower := length_lower nonneg value
  have ellPos : 0 < ell := by linarith
  have piLT : Real.pi < (1571 : ℝ) / 500 := Real.pi_lt_d4.trans (by norm_num)
  have sqLT : Real.pi ^ 2 < ((1571 : ℝ) / 500) ^ 2 :=
    pow_lt_pow_left₀ piLT Real.pi_pos.le (by decide)
  have id : targetHalfWidth ell = Real.pi ^ 2 / (2 * ell) := by
    unfold targetHalfWidth
    field_simp [Real.pi_ne_zero, ellPos.ne']
  have bLT : targetHalfWidth ell < (2154 : ℝ) / 1000 := by
    rw [id]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [ellLower, sqLT]
  linarith [sourceHalfWidth_lower]

/-- The source weight exp(-a) is below the certified numerical weight,
proved by squaring both positive numbers. -/
theorem sourceRadius_lt_majorant : Real.exp (-sourceHalfWidth) < (majorantRatio : ℝ) := by
  have exactSq : Real.exp (-sourceHalfWidth) ^ 2 = (1 : ℝ) / 39 := by
    rw [← Real.exp_nat_mul]
    have arg : ((2 : ℕ) : ℝ) * -sourceHalfWidth = -Real.log 39 := by unfold sourceHalfWidth; push_cast; ring
    rw [arg, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  by_contra bad
  have inOrder := pow_le_pow_left₀ (a := (majorantRatio : ℝ)) (by norm_num [majorantRatio])
    (le_of_not_gt bad) 2
  rw [exactSq] at inOrder
  norm_num [majorantRatio] at inOrder

/-- Increasing the radius and either nonnegative margin can only
increase the sharp two-mode envelope. -/
theorem modeEnvelope_mono {r R B C B' C' : ℝ}
    (rnonneg : 0 ≤ r) (rLe : r ≤ R) (RSmall : R < 1)
    (Bnonneg : 0 ≤ B) (Cnonneg : 0 ≤ C) (hB : B ≤ B') (hC : C ≤ C') :
    2 * r * (B + C * r ^ 2) / (1 - r ^ 4) ≤
      2 * R * (B' + C' * R ^ 2) / (1 - R ^ 4) := by
  have Rnonneg : 0 ≤ R := rnonneg.trans rLe
  have denP : 0 < 1 - R ^ 4 := sub_pos.mpr (pow_lt_one₀ Rnonneg RSmall (by decide))
  have denLe : 1 - R ^ 4 ≤ 1 - r ^ 4 := sub_le_sub_left (pow_le_pow_left₀ rnonneg rLe _) _
  have sumLe : B + C * r ^ 2 ≤ B' + C' * R ^ 2 :=
    add_le_add hB (mul_le_mul hC (pow_le_pow_left₀ rnonneg rLe 2) (sq_nonneg r) (Cnonneg.trans hC))
  have numNonneg : 0 ≤ 2 * r * (B + C * r ^ 2) := by positivity
  have numLe : 2 * r * (B + C * r ^ 2) ≤ 2 * R * (B' + C' * R ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left rLe (by norm_num)) sumLe (by positivity) (by positivity)
  exact (div_le_div_of_nonneg_left numNonneg denP denLe).trans
    (div_le_div_of_nonneg_right numLe denP.le)

open ENNReal Filter
open scoped Topology

open StripFourier (coefficient period)

/-- The actual p row used by the certified integer cell evaluator. -/
def actualPSize (p : ℂ → ℂ) (n : ℤ) : ℝ≥0∞ := ‖coefficient p n‖ₑ

private theorem sourceHalfWidth_pos : 0 < sourceHalfWidth :=
  div_pos (Real.log_pos (by norm_num)) (by norm_num)

/-- The two mean margins are nonnegative at the full source width. This
uses the actual strip inequalities arbitrarily near the edge, not values
of the lift on the edge. -/
theorem actual_lift_meanMargins_nonnegative {a b : ℝ} (aPos : 0 < a)
    (offset : ℂ) (p : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ p (logStrip a))
    (periodic : ∀ z ∈ logStrip a, p (z + (period : ℂ) * Complex.I) = p z)
    (zero : coefficient p 0 = 0)
    (inTarget : ∀ z ∈ logStrip a, |(shiftedLift offset p z).re| < b) :
    0 ≤ b - a - offset.re ∧ 0 ≤ b - a + offset.re := by
  have ineq (x : ℝ) (hx : x ∈ Set.Ioo 0 a) :
      0 ≤ b - x - offset.re ∧ 0 ≤ b - x + offset.re := by
    obtain ⟨plus, minus⟩ := lift_fourier_interiorMargins aPos offset p analytic periodic zero inTarget
      (n := 1) (by decide) x hx
    have scalePos : 0 < 2 * modeRadius 1 x := mul_pos (by norm_num) (Real.exp_pos _)
    exact ⟨nonneg_of_mul_nonneg_right ((norm_nonneg _).trans plus) scalePos,
      nonneg_of_mul_nonneg_right ((norm_nonneg _).trans minus) scalePos⟩
  have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, aPos⟩
  have plus : Continuous (fun x : ℝ => b - x - offset.re) := by fun_prop
  have minus : Continuous (fun x : ℝ => b - x + offset.re) := by fun_prop
  exact ⟨le_of_tendsto_of_tendsto continuousAt_const.continuousWithinAt plus.continuousAt.continuousWithinAt
      (by filter_upwards [Ioo_mem_nhdsLT aPos] with x hx using (ineq x hx).1),
    le_of_tendsto_of_tendsto continuousAt_const.continuousWithinAt minus.continuousAt.continuousWithinAt
      (by filter_upwards [Ioo_mem_nhdsLT aPos] with x hx using (ineq x hx).2)⟩

/-- A normalized actual lift has its real offset in the certified
global shift range. -/
theorem lift_offset_fits_cell {ell : ℝ} (ellNonneg : 0 ≤ ell) (ellValue : Real.cosh ell = 5)
    (offset : ℂ) (p : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ p (logStrip sourceHalfWidth))
    (periodic : ∀ z ∈ logStrip sourceHalfWidth, p (z + (period : ℂ) * Complex.I) = p z)
    (zero : coefficient p 0 = 0)
    (inTarget : ∀ z ∈ logStrip sourceHalfWidth,
      |(shiftedLift offset p z).re| < targetHalfWidth ell) :
    ∃ k < 65, (shiftLower k : ℝ) / 1000 ≤ offset.re ∧ offset.re ≤ (shiftUpper k : ℝ) / 1000 := by
  obtain ⟨left, right⟩ :=
    actual_lift_meanMargins_nonnegative sourceHalfWidth_pos offset p analytic periodic zero inTarget
  have difference := target_minus_source_lt ellNonneg ellValue
  exact shiftCells_cover (by linarith) (by linarith)

private theorem roundRadius_le (n : ℕ) :
    modeRadius n sourceHalfWidth ≤ (majorantRatio : ℝ) ^ n := by
  unfold modeRadius
  rw [show -(n : ℝ) * sourceHalfWidth = (n : ℝ) * (-sourceHalfWidth) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le sourceRadius_lt_majorant.le _

private theorem roundRadius_nonneg (n : ℕ) : 0 ≤ (majorantRatio : ℝ) ^ n :=
  pow_nonneg (by norm_num [majorantRatio]) _

private theorem roundRadius_lt_one (n : ℕ) (positive : 0 < n) :
    (majorantRatio : ℝ) ^ n < 1 :=
  pow_lt_one₀ (by norm_num [majorantRatio]) (by norm_num [majorantRatio]) positive.ne'

private theorem real_initialCoefficientCap (lower upper : ℤ) (n : ℕ) (positive : 0 < n) (s : Bool) :
    let R := (majorantRatio : ℝ) ^ n
    let B := if s then (323 : ℝ) / 1000 + (upper : ℝ) / 1000
      else (323 : ℝ) / 1000 - (lower : ℝ) / 1000
    let C := if s then (323 : ℝ) / 1000 - (lower : ℝ) / 1000
      else (323 : ℝ) / 1000 + (upper : ℝ) / 1000
    (initialCoefficientCap lower upper n s : ℝ) = 2 * R * (B + C * R ^ 2) / (1 - R ^ 4) := by
  intro R B C
  have den : 1 - R ^ 4 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ (roundRadius_nonneg n) (roundRadius_lt_one n positive) (by decide)))
  have rise2 : (majorantRatio : ℝ) ^ (2 * n) = R ^ 2 := by rw [Nat.mul_comm, pow_mul]
  have rise4 : (majorantRatio : ℝ) ^ (4 * n) = R ^ 4 := by rw [Nat.mul_comm, pow_mul]
  cases s <;> simp only [initialCoefficientCap, Bool.false_eq_true, ite_false, ite_true,
    Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_sub, Rat.cast_ofNat,
    Rat.cast_intCast, Rat.cast_one, rise2, rise4, B, C]
  all_goals
    change _ * R / (1000 * (1 - R ^ 4)) = _
    field_simp [den]
    push_cast
    ring

/-- Exact near coefficient cap for the actual lift and the actual signed
cell endpoints. The pointwise coefficient input is no longer supplied. -/
theorem actualP_nearCell {ell : ℝ} (ellNonneg : 0 ≤ ell) (ellValue : Real.cosh ell = 5)
    (offset : ℂ) (p : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ p (logStrip sourceHalfWidth))
    (periodic : ∀ z ∈ logStrip sourceHalfWidth, p (z + (period : ℂ) * Complex.I) = p z)
    (zero : coefficient p 0 = 0)
    (inTarget : ∀ z ∈ logStrip sourceHalfWidth, |(shiftedLift offset p z).re| < targetHalfWidth ell)
    (lower upper : ℤ) (lo : (lower : ℝ) / 1000 ≤ offset.re)
    (hi : offset.re ≤ (upper : ℝ) / 1000)
    (j : ℕ) (positive : 0 < j) (s : Bool) :
    actualPSize p (harmonicIndex j s) ≤ boundRat (initialCoefficientCap lower upper j s) := by
  obtain ⟨bm, cm⟩ :=
    actual_lift_meanMargins_nonnegative sourceHalfWidth_pos offset p analytic periodic zero inTarget
  obtain ⟨pPlus, pMinus⟩ :=
    lift_pModes_boundary_bound sourceHalfWidth_pos offset p analytic periodic zero inTarget positive
  have difference := target_minus_source_lt ellNonneg ellValue
  have left : targetHalfWidth ell - sourceHalfWidth - offset.re ≤ 323 / 1000 - (lower : ℝ) / 1000 :=
    by linarith
  have right : targetHalfWidth ell - sourceHalfWidth + offset.re ≤ 323 / 1000 + (upper : ℝ) / 1000 :=
    by linarith
  unfold actualPSize boundRat
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  rw [real_initialCoefficientCap lower upper j positive s]
  cases s
  · exact pPlus.trans (modeEnvelope_mono (Real.exp_pos _).le (roundRadius_le j)
      (roundRadius_lt_one j positive) bm cm left right)
  · exact pMinus.trans (modeEnvelope_mono (Real.exp_pos _).le (roundRadius_le j)
      (roundRadius_lt_one j positive) cm bm right left)

private theorem weak_envelope_bound {B C : ℝ} (Cnonneg : 0 ≤ C)
    (sum : B + C ≤ (646 : ℝ) / 1000) (j : ℕ) (positive : 0 < j) :
    let R := (majorantRatio : ℝ) ^ j
    2 * R * (B + C * R ^ 2) / (1 - R ^ 4) ≤ 2 * R := by
  intro R
  have kl : (majorantRatio : ℝ) ≤ 1 := by norm_num [majorantRatio]
  have kn : 0 ≤ (majorantRatio : ℝ) := by norm_num [majorantRatio]
  have Rnonneg := roundRadius_nonneg j
  have Rsmall := roundRadius_lt_one j positive
  have Rle : R ≤ (majorantRatio : ℝ) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    calc
      R = (majorantRatio : ℝ) ^ m * (majorantRatio : ℝ) := by change (majorantRatio : ℝ) ^ j = _; rw [hm, pow_succ]
      _ ≤ 1 * (majorantRatio : ℝ) := mul_le_mul_of_nonneg_right (pow_le_one₀ kn kl) kn
      _ = _ := one_mul _
  have R4 := pow_le_pow_left₀ Rnonneg Rle 4
  have r2 : R ^ 2 ≤ 1 := pow_le_one₀ Rnonneg Rsmall.le
  have BCL : B + C * R ^ 2 ≤ B + C :=
    add_le_add le_rfl (by simpa only [mul_one] using mul_le_mul_of_nonneg_left r2 Cnonneg)
  have den : 0 < 1 - R ^ 4 := sub_pos.mpr (pow_lt_one₀ Rnonneg Rsmall (by decide))
  apply (div_le_iff₀ den).mpr
  refine mul_le_mul_of_nonneg_left (BCL.trans (sum.trans ?_)) (by positivity)
  have constant : (646 : ℝ) / 1000 ≤ 1 - (majorantRatio : ℝ) ^ 4 := by norm_num [majorantRatio]
  exact constant.trans (sub_le_sub_left R4 _)

/-- The omitted p modes use the actual far charge from the source.
The estimate is valid for all positive absolute frequencies, so the
specialization to modes ≥17 is immediate. -/
theorem actualP_farCell {ell : ℝ} (ellNonneg : 0 ≤ ell) (ellValue : Real.cosh ell = 5)
    (offset : ℂ) (p : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ p (logStrip sourceHalfWidth))
    (periodic : ∀ z ∈ logStrip sourceHalfWidth, p (z + (period : ℂ) * Complex.I) = p z)
    (zero : coefficient p 0 = 0)
    (inTarget : ∀ z ∈ logStrip sourceHalfWidth, |(shiftedLift offset p z).re| < targetHalfWidth ell)
    (j : ℕ) (positive : 0 < j) (s : Bool) :
    actualPSize p (harmonicIndex j s) ≤ ENNReal.ofReal (2 * (majorantRatio : ℝ) ^ j) := by
  obtain ⟨bm, cm⟩ :=
    actual_lift_meanMargins_nonnegative sourceHalfWidth_pos offset p analytic periodic zero inTarget
  obtain ⟨pPlus, pMinus⟩ :=
    lift_pModes_boundary_bound sourceHalfWidth_pos offset p analytic periodic zero inTarget positive
  have sum : targetHalfWidth ell - sourceHalfWidth - offset.re +
      (targetHalfWidth ell - sourceHalfWidth + offset.re) ≤ (646 : ℝ) / 1000 :=
    by linarith [target_minus_source_lt ellNonneg ellValue]
  unfold actualPSize
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  cases s
  · exact pPlus.trans ((modeEnvelope_mono (Real.exp_pos _).le (roundRadius_le j)
      (roundRadius_lt_one j positive) bm cm le_rfl le_rfl).trans
      (weak_envelope_bound cm sum j positive))
  · exact pMinus.trans ((modeEnvelope_mono (Real.exp_pos _).le (roundRadius_le j)
      (roundRadius_lt_one j positive) cm bm le_rfl le_rfl).trans
      (weak_envelope_bound bm (by linarith only [sum]) j positive))


/-- The actual modular target strip also contains the fixed numerical
strip, from elementary certified bounds for cosh and π. -/
theorem targetHalfWidth_gt_checkedWidth {ell : ℝ} (nonneg : 0 ≤ ell)
    (value : Real.cosh ell = 5) : StripFourier.width < targetHalfWidth ell := by
  have ellPos : 0 < ell := by linarith [length_lower nonneg value]
  have smallEll : ell < (5 : ℝ) / 2 := by
    let x : ℝ := 5 / 2
    have xNonneg : 0 ≤ x := by norm_num [x]
    have lower := (Real.hasSum_cosh x).summable.sum_le_tsum (Finset.range 3)
      (fun (n : ℕ) _ => show 0 ≤ x ^ (2 * n) / ((2 * n).factorial : ℝ) by positivity)
    rw [(Real.hasSum_cosh x).tsum_eq] at lower
    have above : 5 < ∑ i ∈ Finset.range 3, x ^ (2 * i) / ((2 * i).factorial : ℝ) := by
      norm_num [x, Finset.sum_range_succ, Nat.factorial]
    have comp := above.trans_le lower
    rw [← value, Real.cosh_lt_cosh, abs_of_nonneg nonneg, abs_of_nonneg xNonneg] at comp
    exact comp
  unfold targetHalfWidth
  apply (lt_div_iff₀ (by positivity)).mpr
  rw [show StripFourier.width * (2 * (ell / Real.pi)) =
    (StripFourier.width * 2 * ell) / Real.pi by ring]
  apply (div_lt_iff₀ Real.pi_pos).mpr
  norm_num [StripFourier.width]
  nlinarith only [smallEll, Real.pi_gt_d2, sq_nonneg (Real.pi - 3)]


end
end KiwiLean.R400.LaurentCauchy
