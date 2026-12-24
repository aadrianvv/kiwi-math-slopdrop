import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R400: the upper extremal map in a regular source coordinate

Bergweiler–Eremenko, *Goldberg's constants*, §7, (7.2)–(7.6).
The reciprocal Joukowski coordinate treats the end at infinity as an
ordinary interior point. The reflected conformal map is a separate input.
-/

set_option autoImplicit false

open Set Filter Function
open scoped Topology

namespace KiwiLean.R400.UpperExtremal

def unitDisk : Set ℂ := {z | ‖z‖ < 1}

/-- The reciprocal of the exterior slit, with its center included. -/
def doubleSlit : Set ℂ := {u | u.im ≠ 0 ∨ (-1 < u.re ∧ u.re < 1)}

theorem isOpen_doubleSlit : IsOpen doubleSlit :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))

/-- Reciprocal of Joukowski's map; it is regular at the source origin. -/
noncomputable def reciprocalJoukowski (z : ℂ) : ℂ := 2 * z / (1 + z ^ 2)

theorem reciprocalJoukowski_ofReal (t : ℝ) :
    reciprocalJoukowski (t : ℂ) = ((2*t/(1+t^2) : ℝ) : ℂ) := by
  push_cast
  rfl

/-- Exact relation to the old exterior coordinate at ordinary finite points;
the formula is used only off the origin. -/
theorem inv_reciprocalJoukowski_eq_old_coordinate {z : ℂ} (hz : z ≠ 0) :
    -(reciprocalJoukowski z)⁻¹ = ((-z) + (-z)⁻¹)/2 := by
  rw [reciprocalJoukowski, inv_div, inv_neg]
  field_simp
  ring

private theorem norm_mul_lt_one {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖z * w‖ < 1 := by
  rw [norm_mul]
  calc
    _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hw.le (norm_nonneg _)
    _ < _ := by simpa using hz

private theorem one_add_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    1 + z ≠ 0 := by
  intro h
  have : z = -1 := by linear_combination h
  simp [this] at hz

private theorem one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    1 - z ≠ 0 := by
  intro h
  have : z = 1 := by linear_combination -h
  simp [this] at hz

private theorem reciprocalDenominator_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ^ 2 ≠ 0 :=
  one_add_ne_zero_of_norm_lt_one (by simpa only [pow_two] using norm_mul_lt_one hz hz)

theorem reciprocalJoukowski_injOn : InjOn reciprocalJoukowski unitDisk := by
  intro z hz w hw hzw
  have h := (div_eq_div_iff (reciprocalDenominator_ne hz) (reciprocalDenominator_ne hw)).mp hzw
  have heq : (z - w) * (1 - z*w) = 0 := by linear_combination (1 / 2 : ℂ) * h
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right
    (one_sub_ne_zero_of_norm_lt_one (norm_mul_lt_one hz hw)))

private theorem normSq_lt_one {z : ℂ} (hz : ‖z‖ < 1) : Complex.normSq z < 1 := by
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [mul_pos (sub_pos.mpr hz) (show 0 < 1 + ‖z‖ by positivity)]

/-- The reciprocal coordinate preserves the sign of the imaginary part on the disk. -/
theorem reciprocalJoukowski_im (z : ℂ) :
    (reciprocalJoukowski z).im =
      2 * z.im * (1 - Complex.normSq z) / Complex.normSq (1 + z ^ 2) := by
  unfold reciprocalJoukowski
  rw [Complex.div_im, ← sub_div]
  congr 1
  have two_re : (2 : ℂ).re = 2 := rfl
  have two_im : (2 : ℂ).im = 0 := rfl
  simp only [pow_two, Complex.mul_re, Complex.mul_im, two_re, two_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
  ring

theorem reciprocalJoukowski_mapsTo : MapsTo reciprocalJoukowski unitDisk doubleSlit := by
  intro z hz
  change ‖z‖ < 1 at hz
  change (reciprocalJoukowski z).im ≠ 0 ∨
    (-1 < (reciprocalJoukowski z).re ∧ (reciprocalJoukowski z).re < 1)
  by_cases real : z.im = 0
  · right
    have hzreal : z = (z.re : ℂ) := Complex.ext rfl (by simpa using real)
    have hzr : |z.re| < 1 := by
      have h := congrArg norm hzreal
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      exact h ▸ hz
    have hrealValue : (reciprocalJoukowski z).re = 2 * z.re / (1 + z.re ^ 2) := by
      calc
        _ = (reciprocalJoukowski (z.re : ℂ)).re := congrArg (Complex.re ∘ reciprocalJoukowski) hzreal
        _ = _ := by rw [reciprocalJoukowski_ofReal, Complex.ofReal_re]
    rw [hrealValue]
    have signs := abs_lt.mp hzr
    have dpos : 0 < 1 + z.re ^ 2 := by positivity
    constructor
    · apply (lt_div_iff₀ dpos).2
      nlinarith [pow_pos (show 0 < z.re + 1 by linarith [signs.1]) 2]
    · apply (div_lt_iff₀ dpos).2
      nlinarith [pow_pos (show 0 < 1 - z.re by linarith [signs.2]) 2]
  · left
    rw [reciprocalJoukowski_im]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) real)
      (sub_ne_zero.mpr (normSq_lt_one hz).ne.symm))
      (Complex.normSq_pos.mpr (reciprocalDenominator_ne hz)).ne'

theorem hasDerivAt_reciprocalJoukowski {z : ℂ} (hz : z ∈ unitDisk) :
    HasDerivAt reciprocalJoukowski (2 * (1 - z ^ 2) / (1 + z ^ 2)^2) z := by
  have hn : HasDerivAt (fun w : ℂ => 2 * w) 2 z := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  have hd : HasDerivAt (fun w : ℂ => 1 + w^2) (2*z) z := by
    simpa using (hasDerivAt_pow 2 z).const_add (1 : ℂ)
  have numerator : 2 * (1 - z^2) = 2 * (1 + z^2) - (2*z)*(2*z) := by ring
  unfold reciprocalJoukowski
  rw [numerator]
  exact hn.fun_div hd (reciprocalDenominator_ne hz)

theorem deriv_reciprocalJoukowski_ne_zero {z : ℂ} (hz : z ∈ unitDisk) :
    deriv reciprocalJoukowski z ≠ 0 := by
  rw [(hasDerivAt_reciprocalJoukowski hz).deriv]
  exact div_ne_zero (mul_ne_zero (by norm_num)
    (one_sub_ne_zero_of_norm_lt_one (by simpa only [pow_two] using norm_mul_lt_one hz hz)))
    (pow_ne_zero _ (reciprocalDenominator_ne hz))

/-- Real automorphism sending the double-zero position to zero. -/
noncomputable def sourceShift (μ : ℝ) (z : ℂ) : ℂ := (z + (μ : ℂ)) / (1 + (μ : ℂ) * z)

theorem sourceShift_pos_eval (μ : ℝ) :
    sourceShift μ (μ : ℂ) = ((2*μ/(1+μ^2) : ℝ) : ℂ) := by
  push_cast
  simp [sourceShift, two_mul, pow_two]

private theorem norm_coe_lt_one {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) :
    ‖(μ : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hμ₀] using hμ₁

private theorem shiftDenominator_ne {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    {z : ℂ} (hz : ‖z‖ < 1) : 1 + (μ : ℂ) * z ≠ 0 :=
  one_add_ne_zero_of_norm_lt_one (norm_mul_lt_one (norm_coe_lt_one hμ₀ hμ₁) hz)

theorem sourceShift_mapsTo {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) :
    MapsTo (sourceShift μ) unitDisk unitDisk := by
  intro z hz
  change ‖z‖ < 1 at hz
  change ‖sourceShift μ z‖ < 1
  have μsq : μ ^ 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hμ₁) (show 0 < 1+μ by linarith)]
  have balance : Complex.normSq (1 + (μ : ℂ)*z) - Complex.normSq (z + (μ : ℂ)) =
      (1 - μ^2) * (1 - Complex.normSq z) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have less : Complex.normSq (z + (μ : ℂ)) < Complex.normSq (1 + (μ : ℂ)*z) := by
    have h := mul_pos (sub_pos.mpr μsq) (sub_pos.mpr (normSq_lt_one hz))
    linarith
  have hsq : Complex.normSq (sourceShift μ z) < 1 := by
    rw [sourceShift, Complex.normSq_div]
    exact (div_lt_one₀ (Complex.normSq_pos.mpr (shiftDenominator_ne hμ₀ hμ₁ hz))).2 less
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (sourceShift μ z)]

private theorem shiftNumerator_ne {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) :
    1 - (μ : ℂ)^2 ≠ 0 :=
  one_sub_ne_zero_of_norm_lt_one (by
    simpa only [pow_two] using (norm_mul_lt_one (norm_coe_lt_one hμ₀ hμ₁) (norm_coe_lt_one hμ₀ hμ₁)))

theorem sourceShift_injOn {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) :
    InjOn (sourceShift μ) unitDisk := by
  intro z hz w hw hzw
  have h := (div_eq_div_iff (shiftDenominator_ne hμ₀ hμ₁ hz)
    (shiftDenominator_ne hμ₀ hμ₁ hw)).mp hzw
  have heq : (z - w) * (1 - (μ : ℂ)^2) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (shiftNumerator_ne hμ₀ hμ₁))

theorem hasDerivAt_sourceShift {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    {z : ℂ} (hz : z ∈ unitDisk) :
    HasDerivAt (sourceShift μ) ((1 - (μ : ℂ)^2) / (1 + (μ : ℂ)*z)^2) z := by
  have hn : HasDerivAt (fun w : ℂ => w + (μ : ℂ)) 1 z := (hasDerivAt_id z).add_const _
  have hd : HasDerivAt (fun w : ℂ => 1 + (μ : ℂ)*w) (μ : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (μ : ℂ)).const_add (1 : ℂ)
  have numerator : 1 - (μ : ℂ)^2 = 1 * (1 + (μ : ℂ)*z) - (z + (μ : ℂ))*(μ : ℂ) := by ring
  unfold sourceShift
  rw [numerator]
  exact hn.fun_div hd (shiftDenominator_ne hμ₀ hμ₁ hz)

theorem deriv_sourceShift_ne_zero {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    {z : ℂ} (hz : z ∈ unitDisk) : deriv (sourceShift μ) z ≠ 0 := by
  rw [(hasDerivAt_sourceShift hμ₀ hμ₁ hz).deriv]
  exact div_ne_zero (shiftNumerator_ne hμ₀ hμ₁) (pow_ne_zero _ (shiftDenominator_ne hμ₀ hμ₁ hz))


private theorem analyticAt_reciprocalJoukowski {z : ℂ} (hz : z ∈ unitDisk) :
    AnalyticAt ℂ reciprocalJoukowski z :=
  (show AnalyticAt ℂ (fun w : ℂ => 2*w) z from by fun_prop).div
    (show AnalyticAt ℂ (fun w : ℂ => 1+w^2) z from by fun_prop) (reciprocalDenominator_ne hz)

private theorem analyticAt_sourceShift {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    {z : ℂ} (hz : z ∈ unitDisk) : AnalyticAt ℂ (sourceShift μ) z :=
  (show AnalyticAt ℂ (fun w : ℂ => w + (μ : ℂ)) z from by fun_prop).div
    (show AnalyticAt ℂ (fun w : ℂ => 1 + (μ : ℂ)*w) z from by fun_prop)
    (shiftDenominator_ne hμ₀ hμ₁ hz)

/-- The regular coordinate is `-1/J(χ(-z))` away from the source cusp,
where `χ` and `J` are the maps in BE (7.2)–(7.6). -/
noncomputable def regularCoordinate (μ : ℝ) : ℂ → ℂ :=
  reciprocalJoukowski ∘ sourceShift μ

theorem regularCoordinate_injOn {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) :
    InjOn (regularCoordinate μ) unitDisk :=
  reciprocalJoukowski_injOn.comp (sourceShift_injOn hμ₀ hμ₁) (sourceShift_mapsTo hμ₀ hμ₁)

theorem regularCoordinate_mapsTo {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) :
    MapsTo (regularCoordinate μ) unitDisk doubleSlit :=
  reciprocalJoukowski_mapsTo.comp (sourceShift_mapsTo hμ₀ hμ₁)

theorem analyticAt_regularCoordinate {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    {z : ℂ} (hz : z ∈ unitDisk) : AnalyticAt ℂ (regularCoordinate μ) z :=
  (analyticAt_reciprocalJoukowski (sourceShift_mapsTo hμ₀ hμ₁ hz)).comp
    (analyticAt_sourceShift hμ₀ hμ₁ hz)

theorem deriv_regularCoordinate_ne_zero {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    {z : ℂ} (hz : z ∈ unitDisk) : deriv (regularCoordinate μ) z ≠ 0 := by
  have shifted := sourceShift_mapsTo hμ₀ hμ₁ hz
  have outer := hasDerivAt_reciprocalJoukowski shifted
  have inner := hasDerivAt_sourceShift hμ₀ hμ₁ hz
  change deriv (reciprocalJoukowski ∘ sourceShift μ) z ≠ 0
  rw [(outer.comp z inner).deriv, ← outer.deriv, ← inner.deriv]
  exact mul_ne_zero (deriv_reciprocalJoukowski_ne_zero shifted) (deriv_sourceShift_ne_zero hμ₀ hμ₁ hz)

theorem regularCoordinate_neg_mark (μ : ℝ) : regularCoordinate μ (-(μ : ℂ)) = 0 := by
  simp [regularCoordinate, sourceShift, reciprocalJoukowski]

/-- The other marked coordinate, equal to `1/a` in BE (7.1), (7.3), (7.5). -/
noncomputable def positiveMark (μ : ℝ) : ℂ := regularCoordinate μ (μ : ℂ)

theorem positiveMark_formula (μ : ℝ) :
    positiveMark μ = ((4 * μ * (1 + μ^2) / (1 + 6*μ^2 + μ^4) : ℝ) : ℂ) := by
  have dpos : 0 < 1 + μ^2 := by positivity
  have epos : 0 < 1 + (2*μ/(1+μ^2))^2 := by positivity
  have ppos : 0 < 1 + 6*μ^2 + μ^4 := by positivity
  rw [positiveMark, regularCoordinate, Function.comp_apply, sourceShift_pos_eval]
  unfold reciprocalJoukowski
  norm_cast
  field_simp
  ring

private theorem inDisk_pos_mark {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) :
    ((μ : ℝ) : ℂ) ∈ unitDisk :=
  norm_coe_lt_one hμ₀ hμ₁

private theorem inDisk_neg_mark {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) :
    -(μ : ℂ) ∈ unitDisk := by
  change ‖(-(μ : ℂ))‖ < 1
  simpa only [norm_neg] using norm_coe_lt_one hμ₀ hμ₁

theorem positiveMark_mem {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) :
    positiveMark μ ∈ doubleSlit :=
  regularCoordinate_mapsTo hμ₀ hμ₁ (inDisk_pos_mark hμ₀ hμ₁)

theorem positiveMark_ne_zero {μ : ℝ} (hμ₀ : 0 < μ) : positiveMark μ ≠ 0 := by
  rw [positiveMark_formula]
  exact_mod_cast (show (4 * μ * (1 + μ^2) / (1 + 6*μ^2 + μ^4) : ℝ) ≠ 0 from by positivity)


/-- Positive magnitude of the negative root q in BE (7.3). -/
noncomputable def coveringPhase (a : ℝ) : ℝ := a - Real.sqrt (a^2 - 1)

private theorem coveringPhase_bounds {a : ℝ} (ha : 1 < a) :
    0 < coveringPhase a ∧ coveringPhase a < 1 := by
  have a₀ : 0 < a := by linarith
  have hrad : 0 < a ^ 2 - 1 := by nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < a+1 by linarith)]
  have hsq := Real.sq_sqrt hrad.le
  unfold coveringPhase
  constructor
  · by_contra! h
    have hle := pow_le_pow_left₀ a₀.le (sub_nonpos.mp h) 2
    linarith
  · by_contra! h
    have hle : Real.sqrt (a^2 - 1) ≤ a - 1 := by linarith
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg (a^2 - 1)) hle 2
    nlinarith

private theorem phaseEquation {a : ℝ} (ha : 1 < a) :
    2*a*coveringPhase a = 1 + (coveringPhase a)^2 := by
  have hrad : 0 ≤ a ^ 2 - 1 := by nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < a+1 by linarith)]
  unfold coveringPhase
  linear_combination -(Real.sq_sqrt hrad)

/-- BE (7.5) with the removable subtraction rationalized. -/
noncomputable def coveringParameter (a : ℝ) : ℝ :=
  coveringPhase a / (1 + Real.sqrt (1 - (coveringPhase a)^2))

theorem coveringParameter_bounds {a : ℝ} (ha : 1 < a) :
    0 < coveringParameter a ∧ coveringParameter a < 1 := by
  obtain ⟨hpos, hsmall⟩ := coveringPhase_bounds ha
  unfold coveringParameter
  have hden : 1 ≤ 1 + Real.sqrt (1 - coveringPhase a^2) := by
    linarith [Real.sqrt_nonneg (1 - coveringPhase a^2)]
  exact ⟨div_pos hpos (zero_lt_one.trans_le hden), (div_le_self hpos.le hden).trans_lt hsmall⟩

private theorem phaseSquare_lt_one {a : ℝ} (ha : 1 < a) : coveringPhase a ^ 2 < 1 := by
  obtain ⟨hpos, hsmall⟩ := coveringPhase_bounds ha
  nlinarith [mul_pos (sub_pos.mpr hsmall) (show 0 < 1 + coveringPhase a by linarith)]

theorem coveringParameter_eq_BE {a : ℝ} (ha : 1 < a) :
    let q := -a + Real.sqrt (a^2 - 1)
    coveringParameter a = (-1 + Real.sqrt (1 - q^2)) / q := by
  dsimp only
  have q : -a + Real.sqrt (a^2 - 1) = -coveringPhase a := by
    unfold coveringPhase
    ring
  rw [q, show (-coveringPhase a)^2 = coveringPhase a^2 by ring, coveringParameter]
  have hden : 0 < 1 + Real.sqrt (1 - coveringPhase a^2) := by positivity
  apply (div_eq_div_iff hden.ne' (neg_ne_zero.mpr (coveringPhase_bounds ha).1.ne')).2
  linear_combination -(Real.sq_sqrt (sub_nonneg.mpr (phaseSquare_lt_one ha).le))

private theorem shiftedParameter {a : ℝ} (ha : 1 < a) :
    (2 * coveringParameter a) / (1 + coveringParameter a^2) = coveringPhase a := by
  set b := coveringPhase a
  set x := Real.sqrt (1 - b^2)
  have hx : x^2 = 1-b^2 := Real.sq_sqrt (sub_nonneg.mpr (phaseSquare_lt_one ha).le)
  have hx₀ : 0 < 1+x := by
    have : 0 ≤ x := Real.sqrt_nonneg _
    linarith
  have h : 2 * (b/(1+x)) = b * (1 + (b/(1+x))^2) := by
    field_simp [hx₀.ne']
    linear_combination -b*hx
  exact (div_eq_iff (by positivity : 1 + coveringParameter a^2 ≠ 0)).mpr h

/-- The finite marked point in the regular chart is exactly the image of
BE's old point `-a` under the coordinate `u = -1/z`. -/
theorem positiveMark_coveringParameter {a : ℝ} (ha : 1 < a) :
    positiveMark (coveringParameter a) = ((1/a : ℝ) : ℂ) := by
  rw [positiveMark, regularCoordinate, Function.comp_apply, sourceShift_pos_eval,
    shiftedParameter ha, reciprocalJoukowski_ofReal]
  congr 1
  have h := phaseEquation ha
  apply (div_eq_div_iff (by positivity : 1 + coveringPhase a^2 ≠ 0)
    (by linarith : a ≠ 0)).2
  nlinarith

/-- A nonzero leading cusp coefficient determines the exact order after removal.
The divided function is regularized first, so the conclusion uses no
preassigned derivative at the missing point. -/
theorem analyticOrderAt_update_of_cuspLimit {f : ℂ → ℂ} {c a : ℂ} {m : ℕ}
    (hpos : 0 < m) (ha : a ≠ 0)
    (hhol : ∀ᶠ z in 𝓝[≠] c, AnalyticAt ℂ f z)
    (leading : Tendsto (fun z => f z / (z - c)^m) (𝓝[≠] c) (𝓝 a)) :
    AnalyticAt ℂ (Function.update f c 0) c ∧
      analyticOrderAt (Function.update f c 0) c = (m : ℕ∞) := by
  let q := fun z => f z / (z-c)^m
  let Q := Function.update q c a
  let s : Set ℂ := {z | z ≠ c → AnalyticAt ℂ f z}
  have hs : s ∈ 𝓝 c := by
    change ∀ᶠ z in 𝓝 c, z ≠ c → AnalyticAt ℂ f z
    simpa only [mem_compl_iff, mem_singleton_iff] using
      (eventually_nhdsWithin_iff.mp hhol)
  have hQcont : ContinuousAt Q c := continuousAt_update_same.mpr leading
  have hQoff : DifferentiableOn ℂ Q (s \ {c}) := by
    intro z hz
    have hzc : z ≠ c := hz.2
    have hA : AnalyticAt ℂ f z := hz.1 hzc
    have hq : AnalyticAt ℂ q z :=
      hA.div (show AnalyticAt ℂ (fun w : ℂ => (w - c)^m) z from by fun_prop)
        (pow_ne_zero _ (sub_ne_zero.mpr hzc))
    have hEq : q =ᶠ[𝓝 z] Q :=
      (eventually_ne_nhds hzc).mono fun w hw => (Function.update_of_ne hw a q).symm
    exact (hq.congr hEq).differentiableAt.differentiableWithinAt
  have hQa : AnalyticAt ℂ Q c :=
    ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).1 ⟨hQoff, hQcont⟩).analyticAt hs
  have factored : Function.update f c 0 =ᶠ[𝓝 c] fun z => (z-c)^m * Q z :=
    Eventually.of_forall fun z => by
      by_cases eq : z = c
      · subst z
        simp [Nat.ne_of_gt hpos]
      · change Function.update f c 0 z = (z-c)^m * Q z
        rw [Function.update_of_ne eq, show Q z = q z from Function.update_of_ne eq _ _]
        exact (mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr eq))).symm
  have hMer : AnalyticAt ℂ (Function.update f c 0) c :=
    ((show AnalyticAt ℂ (fun z : ℂ => (z-c)^m) c from by fun_prop).mul hQa).congr factored.symm
  exact ⟨hMer, hMer.analyticOrderAt_eq_natCast.mpr
    ⟨Q, hQa, by simpa [Q] using ha, factored.mono fun _ hz => by simpa only [smul_eq_mul] using hz⟩⟩

/-- Exact external data needed from BE's reflected map in reciprocal
coordinates. No source-disk competitor is included among the fields. -/
structure ReflectedMap (μ : ℝ) where
  value : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ value doubleSlit
  zero_iff : ∀ u ∈ doubleSlit, value u = 0 ↔ u = 0
  one_iff : ∀ u ∈ doubleSlit, value u = 1 ↔ u = positiveMark μ
  double_zero : analyticOrderAt value 0 = 2
  simple_one : analyticOrderAt (fun u => value u - 1) (positiveMark μ) = 1

/-- The assembled holomorphic witness, oriented as in BE's introduction:
the double zero is at `-μ` and the simple 1-point at `μ`. -/
noncomputable def extremalMap {μ : ℝ} (T : ReflectedMap μ) : ℂ → ℂ :=
  T.value ∘ regularCoordinate μ

theorem extremalMap_analytic {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) (T : ReflectedMap μ) :
    AnalyticOnNhd ℂ (extremalMap T) unitDisk := by
  intro z hz
  exact (T.analytic _ (regularCoordinate_mapsTo hμ₀ hμ₁ hz)).comp
    (analyticAt_regularCoordinate hμ₀ hμ₁ hz)

theorem extremalMap_zero_iff {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (T : ReflectedMap μ) {z : ℂ} (hz : z ∈ unitDisk) :
    extremalMap T z = 0 ↔ z = -(μ : ℂ) := by
  rw [extremalMap, Function.comp_apply, T.zero_iff _ (regularCoordinate_mapsTo hμ₀ hμ₁ hz),
    ← regularCoordinate_neg_mark μ]
  exact (regularCoordinate_injOn hμ₀ hμ₁).eq_iff hz (inDisk_neg_mark hμ₀ hμ₁)

theorem extremalMap_one_iff {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1)
    (T : ReflectedMap μ) {z : ℂ} (hz : z ∈ unitDisk) :
    extremalMap T z = 1 ↔ z = (μ : ℂ) := by
  rw [extremalMap, Function.comp_apply, T.one_iff _ (regularCoordinate_mapsTo hμ₀ hμ₁ hz), positiveMark]
  exact (regularCoordinate_injOn hμ₀ hμ₁).eq_iff hz (inDisk_pos_mark hμ₀ hμ₁)

theorem extremalMap_double_zero {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) (T : ReflectedMap μ) :
    analyticOrderAt (extremalMap T) (-(μ : ℂ)) = 2 := by
  have hz := inDisk_neg_mark hμ₀ hμ₁
  rw [extremalMap, analyticOrderAt_comp_of_deriv_ne_zero (analyticAt_regularCoordinate hμ₀ hμ₁ hz)
      (deriv_regularCoordinate_ne_zero hμ₀ hμ₁ hz), regularCoordinate_neg_mark]
  exact T.double_zero

theorem extremalMap_simple_one {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) (T : ReflectedMap μ) :
    analyticOrderAt (fun z => extremalMap T z - 1) (μ : ℂ) = 1 := by
  have hz := inDisk_pos_mark hμ₀ hμ₁
  change analyticOrderAt ((fun u => T.value u - 1) ∘ regularCoordinate μ) (μ : ℂ) = 1
  rw [analyticOrderAt_comp_of_deriv_ne_zero (analyticAt_regularCoordinate hμ₀ hμ₁ hz)
    (deriv_regularCoordinate_ne_zero hμ₀ hμ₁ hz)]
  exact T.simple_one

/-- The largest modulus of a zero or a 1-point in the given disk. -/
noncomputable def markedRadius (f : ℂ → ℂ) : ℝ :=
  sSup (norm '' {z | z ∈ unitDisk ∧ (f z = 0 ∨ f z = 1)})

theorem extremalMap_markedRadius {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) (T : ReflectedMap μ) :
    markedRadius (extremalMap T) = μ := by
  have hn : ‖(μ : ℂ)‖ = μ := by simp [Complex.norm_real, Real.norm_of_nonneg hμ₀]
  suffices hr : norm '' {z | z ∈ unitDisk ∧ (extremalMap T z = 0 ∨ extremalMap T z = 1)} = {μ} by
    rw [markedRadius, hr, csSup_singleton]
  ext r
  simp only [Set.mem_image, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨z, ⟨hz, h | h⟩, rfl⟩
    · rw [(extremalMap_zero_iff hμ₀ hμ₁ T hz).mp h, norm_neg, hn]
    · rw [(extremalMap_one_iff hμ₀ hμ₁ T hz).mp h, hn]
  · intro hr
    rw [hr]
    have hz := inDisk_pos_mark hμ₀ hμ₁
    exact ⟨(μ : ℂ), ⟨hz, Or.inr ((extremalMap_one_iff hμ₀ hμ₁ T hz).mpr rfl)⟩, hn⟩

/-- Sharp upper-bound witness, conditional on the original reflected
conformal map, with the exact two positions and multiplicities. This is
neither the lower inequality nor the characterization of all extremizers. -/
theorem exists_marked_holomorphic_witness {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (T : ReflectedMap μ) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h unitDisk ∧
      (∀ z ∈ unitDisk, h z = 0 ↔ z = -(μ : ℂ)) ∧
      (∀ z ∈ unitDisk, h z = 1 ↔ z = (μ : ℂ)) ∧
      analyticOrderAt h (-(μ : ℂ)) = 2 ∧
      analyticOrderAt (fun z => h z - 1) (μ : ℂ) = 1 ∧ markedRadius h = μ :=
  ⟨extremalMap T, extremalMap_analytic hμ₀.le hμ₁ T,
    fun _ hz => extremalMap_zero_iff hμ₀.le hμ₁ T hz,
    fun _ hz => extremalMap_one_iff hμ₀.le hμ₁ T hz,
    extremalMap_double_zero hμ₀.le hμ₁ T, extremalMap_simple_one hμ₀.le hμ₁ T,
    extremalMap_markedRadius hμ₀.le hμ₁ T⟩

/-- The genuine outstanding conformal input: omission off the two cusp
coordinates and their two nonzero leading coefficients. The puncture values
of `raw` themselves are not constrained. -/
structure PuncturedSlitData (μ : ℝ) where
  raw : ℂ → ℂ
  analytic_off : ∀ u ∈ doubleSlit, u ≠ 0 → u ≠ positiveMark μ → AnalyticAt ℂ raw u
  omits_off : ∀ u ∈ doubleSlit, u ≠ 0 → u ≠ positiveMark μ → raw u ≠ 0 ∧ raw u ≠ 1
  zeroCoeff : ℂ
  oneCoeff : ℂ
  zeroCoeff_ne : zeroCoeff ≠ 0
  oneCoeff_ne : oneCoeff ≠ 0
  zeroLimit : Tendsto (fun u => raw u / u^2) (𝓝[≠] (0 : ℂ)) (𝓝 zeroCoeff)
  oneLimit : Tendsto (fun u => (raw u - 1) / (u - positiveMark μ)) (𝓝[≠] positiveMark μ) (𝓝 oneCoeff)

/-- Fill only the two cusp values in the reciprocal chart. -/
noncomputable def completeSlit (μ : ℝ) (raw : ℂ → ℂ) : ℂ → ℂ :=
  Function.update (Function.update raw 0 0) (positiveMark μ) 1

private theorem slit_off_puncture {c d : ℂ} (hc : c ∈ doubleSlit) (hne : c ≠ d) :
    ∀ᶠ u in 𝓝[≠] c, u ∈ doubleSlit ∧ u ≠ c ∧ u ≠ d := by
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [(isOpen_doubleSlit.mem_nhds hc : ∀ᶠ u in 𝓝 c, u ∈ doubleSlit),
    eventually_ne_nhds hne] with u hu hud huc
  exact ⟨hu, huc, hud⟩

/-- Complete the reflected map from its genuine punctured-limit data.
The orders are conclusions of the checked removable-singularity argument. -/
noncomputable def ReflectedMap.ofPuncturedSlit {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (D : PuncturedSlitData μ) : ReflectedMap μ := by
  have pb : positiveMark μ ≠ 0 := positiveMark_ne_zero hμ₀
  have zmem : (0 : ℂ) ∈ doubleSlit := Or.inr (by norm_num)
  have pmem : positiveMark μ ∈ doubleSlit := positiveMark_mem hμ₀.le hμ₁
  let S := completeSlit μ D.raw
  have atZero : S 0 = 0 := by simp [S, completeSlit, Function.update_of_ne pb.symm]
  have atOne : S (positiveMark μ) = 1 := by simp [S, completeSlit]
  have away : ∀ {u : ℂ}, u ≠ 0 → u ≠ positiveMark μ → S u = D.raw u := by
    intro u h₀ h₁
    simp [S, completeSlit, Function.update_of_ne h₀, Function.update_of_ne h₁]
  have zoff : ∀ᶠ u in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ D.raw u :=
    (slit_off_puncture zmem pb.symm).mono fun u h => D.analytic_off u h.1 h.2.1 h.2.2
  have poff : ∀ᶠ u in 𝓝[≠] positiveMark μ, AnalyticAt ℂ (fun w => D.raw w - 1) u :=
    (slit_off_puncture pmem pb).mono fun u h =>
      (D.analytic_off u h.1 h.2.2 h.2.1).sub analyticAt_const
  have dz := analyticOrderAt_update_of_cuspLimit (m := 2) (by decide) D.zeroCoeff_ne zoff
    (by simpa only [sub_zero] using D.zeroLimit)
  have dp := analyticOrderAt_update_of_cuspLimit (m := 1) (by decide) D.oneCoeff_ne poff
    (by simpa only [pow_one] using D.oneLimit)
  have zgerm : S =ᶠ[𝓝 0] Function.update D.raw 0 0 :=
    (eventually_ne_nhds pb.symm).mono fun u h => Function.update_of_ne h _ _
  have pgerm : (fun u => S u - 1) =ᶠ[𝓝 (positiveMark μ)]
      Function.update (fun w => D.raw w - 1) (positiveMark μ) 0 := by
    filter_upwards [eventually_ne_nhds pb] with u hu
    by_cases eq : u = positiveMark μ
    · subst u
      simp [atOne]
    · rw [Function.update_of_ne eq, away hu eq]
  refine ⟨S, ?_, ?_, ?_, (analyticOrderAt_congr zgerm).trans dz.2,
    (analyticOrderAt_congr pgerm).trans dp.2⟩
  · intro u hu
    by_cases hz : u = 0
    · subst u
      exact dz.1.congr zgerm.symm
    by_cases hp : u = positiveMark μ
    · subst u
      have hp := (dp.1.congr pgerm.symm).add (analyticAt_const :
        AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) (positiveMark μ))
      exact hp.congr (Eventually.of_forall fun w => sub_add_cancel (S w) 1)
    have germ : D.raw =ᶠ[𝓝 u] S := by
      filter_upwards [eventually_ne_nhds hz, eventually_ne_nhds hp] with w hw₀ hw₁
      exact (away hw₀ hw₁).symm
    exact (D.analytic_off u hu hz hp).congr germ
  · intro u hu
    by_cases hz : u = 0
    · subst u
      simp [atZero]
    by_cases hp : u = positiveMark μ
    · subst u
      simp [atOne, pb]
    simp [away hz hp, hz, (D.omits_off u hu hz hp).1]
  · intro u hu
    by_cases hz : u = 0
    · subst u
      simp [atZero, pb.symm]
    by_cases hp : u = positiveMark μ
    · subst u
      simp [atOne]
    simp [away hz hp, hp, (D.omits_off u hu hz hp).2]

/-- Upper existence from the punctured BE input; it assumes neither
analytic extension nor analytic multiplicities at the missing values. -/
theorem exists_marked_holomorphic_witness_of_puncturedSlit {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (D : PuncturedSlitData μ) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h unitDisk ∧
      (∀ z ∈ unitDisk, h z = 0 ↔ z = -(μ : ℂ)) ∧
      (∀ z ∈ unitDisk, h z = 1 ↔ z = (μ : ℂ)) ∧
      analyticOrderAt h (-(μ : ℂ)) = 2 ∧
      analyticOrderAt (fun z => h z - 1) (μ : ℂ) = 1 ∧ markedRadius h = μ :=
  exists_marked_holomorphic_witness hμ₀ hμ₁ (ReflectedMap.ofPuncturedSlit hμ₀ hμ₁ D)

end KiwiLean.R400.UpperExtremal
