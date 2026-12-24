module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exact arithmetic of the R400 fixed-count μ comparison

This is the numerical certificate in FIXED-COUNTS.md §6. It
proves the exact polynomial positivity on the full half-line, the
algebraic center margin and the tangent bound. The harmonic
comparison and the identification of μ with the covering parameter
are logically separate, not assumed to have been numerically checked.
-/

namespace KiwiLean.R400.FixedMuArithmetic

def boundaryNumerator (s : ℝ) : ℝ :=
  880533504 * s ^ 8 + 9201867264 * s ^ 7 + 28686482560 * s ^ 6 +
    36171441080 * s ^ 5 + 13551109710 * s ^ 4 - 6719574449 * s ^ 3 -
    2055448264 * s ^ 2 + 606794595 * s + 2079000

def positiveShift (t : ℝ) : ℝ :=
  1058739701760 +
    3723016497152 * t +
    361359129788416 * t ^ 2 +
    2602397447094272 * t ^ 3 +
    5959321550848000 * t ^ 4 +
    6032528672030720 * t ^ 5 +
    3036327700332544 * t ^ 6 +
    718466860449792 * t ^ 7 +
    57706643718144 * t ^ 8

def positiveReciprocalShift (t : ℝ) : ℝ :=
  1058739701760 +
    1884790872448 * t +
    2857148649440 * t ^ 2 +
    2102981253880 * t ^ 3 +
    782327610170 * t ^ 4 +
    155283787135 * t ^ 5 +
    15866192396 * t ^ 6 +
    673322595 * t ^ 7 +
    2079000 * t ^ 8

theorem positiveShift_value (t : ℝ) :
    65536 * boundaryNumerator (1 / 4 + t) = positiveShift t := by
  unfold boundaryNumerator positiveShift
  ring

theorem positiveReciprocalShift_value {t : ℝ} (ht : 0 ≤ t) :
    (4 + t) ^ 8 * boundaryNumerator (1 / (4 + t)) = positiveReciprocalShift t := by
  have den : (4 : ℝ) + t ≠ 0 := by positivity
  unfold boundaryNumerator positiveReciprocalShift
  field_simp [den]
  ring

/-- The two positive coefficient expansions cover complementary
parts of the whole boundary, including s=0 separately. -/
theorem boundaryNumerator_pos {s : ℝ} (hs : 0 ≤ s) : 0 < boundaryNumerator s := by
  by_cases high : 1 / 4 ≤ s
  · let t := s - 1 / 4
    have ht : 0 ≤ t := sub_nonneg.mpr high
    have htEq : s = 1 / 4 + t := by unfold t; ring
    rw [htEq]
    have positive : 0 < positiveShift t := by unfold positiveShift; positivity
    rw [← positiveShift_value] at positive
    exact pos_of_mul_pos_right positive (by norm_num)
  · by_cases zero : s = 0
    · norm_num [zero, boundaryNumerator]
    · have spos : 0 < s := lt_of_le_of_ne hs (Ne.symm zero)
      have upper : s < 1 / 4 := lt_of_not_ge high
      let t : ℝ := 1 / s - 4
      have ht : 0 ≤ t := sub_nonneg.mpr ((le_div_iff₀ spos).mpr (by linarith))
      have den : 4 + t = 1 / s := by unfold t; ring
      have point : 1 / (4 + t) = s := by rw [den, one_div_div, div_one]
      have positive : 0 < positiveReciprocalShift t := by unfold positiveReciprocalShift; positivity
      rw [← positiveReciprocalShift_value ht, point] at positive
      exact pos_of_mul_pos_right positive (by positivity)

noncomputable def centerValue : ℝ :=
  Real.sqrt 2 / 100000 * (89384 + (4 * 1498 - 2 * 76396) / 7)

/-- This strict margin is compared exactly, not using the displayed
decimal for μ. -/
theorem centerValue_gt : (96749 : ℝ) / 100000 < centerValue := by
  have sqrtLower : (1414213 : ℝ) / 1000000 < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  unfold centerValue
  linarith

theorem tan_small_lt_one_div_39 :
    Real.tan ((3251 : ℝ) / 100000 * Real.pi / 4) < 1 / 39 := by
  let x : ℝ := (3251 : ℝ) / 100000 * Real.pi / 4
  have hx : 0 ≤ x := by unfold x; positivity
  have upper : x ≤ (256 : ℝ) / 10000 := by
    unfold x
    linarith [Real.pi_lt_d4]
  have sq : x ^ 2 ≤ ((256 : ℝ) / 10000) ^ 2 := pow_le_pow_left₀ hx upper 2
  have lowerCos := Real.one_sub_sq_div_two_le_cos (x := x)
  have posCos : 0 < Real.cos x := by linarith
  change Real.tan x < _
  rw [Real.tan_eq_sin_div_cos]
  apply (div_lt_iff₀ posCos).mpr
  have sine := Real.sin_le hx
  linarith

/-- The exact final inequality, once the bounded harmonic comparison
and the BE trigonometric parameter identity have been supplied. -/
theorem mu_lt_of_comparison {omega mu : ℝ} (hw : omega ≤ 1 / 2)
    (comparison : centerValue ≤ 2 * omega)
    (parameter : mu = Real.tan (Real.pi * (1 - 2 * omega) / 4)) :
    mu < 1 / 39 := by
  have half : 2 * omega > (96749 : ℝ) / 100000 := centerValue_gt.trans_le comparison
  have hpos : 0 ≤ Real.pi * (1 - 2 * omega) / 4 :=
    div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by norm_num)
  have cmp : Real.pi * (1 - 2 * omega) / 4 < (3251 : ℝ) / 100000 * Real.pi / 4 := by
    have hdiff : 0 < Real.pi * (2 * omega - (96749 : ℝ) / 100000) :=
      mul_pos Real.pi_pos (sub_pos.mpr half)
    linarith
  have edge : (3251 : ℝ) / 100000 * Real.pi / 4 < Real.pi / 2 :=
    by linarith [Real.pi_pos]
  rw [parameter]
  exact (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hpos edge cmp).trans tan_small_lt_one_div_39

end KiwiLean.R400.FixedMuArithmetic
