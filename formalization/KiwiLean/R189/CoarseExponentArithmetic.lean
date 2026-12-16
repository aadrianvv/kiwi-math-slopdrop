import KiwiLean.R189.MatchedUniformEndpoints

/-!
# R189: the exact coarse numerical exponent

Write x = n+1 and s = e⁻¹⁰⁰/x¹⁰². In the actual common window,
the peel endpoints contribute x·s⁻⁷ = e⁷⁰⁰x⁷¹⁵, while
the bounded-rank stop needs only s⁻¹. Thus lower and upper endpoints
have exponents -715 and 715, giving ratio exponent 1430. The
source's QR/shear prefactor 4n(n+1)^10 then gives exponent 1441.
These are numerical consequences only, not a shear theorem.
-/

noncomputable section

open KiwiLean.R189.MatchedUniformEndpoints KiwiLean.R189.BoundedRankStop

namespace KiwiLean.R189.CoarseExponentArithmetic

private def widthConstant : ℝ := Real.exp (-100)
private def minConstant : ℝ := Real.sqrt (Real.log 2 / Real.pi)

private theorem widthConstant_pos : 0 < widthConstant := Real.exp_pos _
private theorem minConstant_pos : 0 < minConstant :=
  Real.sqrt_pos_of_pos (div_pos (Real.log_pos (by norm_num)) Real.pi_pos)

private theorem lossConstant_pos : 0 < projectionFactor := by
  unfold projectionFactor
  positivity

/-- An absolute coefficient for the lower window. -/
def lowerConstant : ℝ :=
  min (widthConstant ^ 7 / 8) (projectionFactor ^ 8192 * widthConstant * minConstant)

/-- An absolute coefficient for the upper window. -/
def upperConstant : ℝ :=
  max (2 / widthConstant ^ 7) (8193 / (widthConstant * minConstant))

theorem lowerConstant_pos : 0 < lowerConstant := by
  unfold lowerConstant
  exact lt_min (div_pos (pow_pos widthConstant_pos _) (by norm_num))
    (mul_pos (mul_pos (pow_pos lossConstant_pos _) widthConstant_pos) minConstant_pos)

theorem upperConstant_pos : 0 < upperConstant :=
  (div_pos (by norm_num : (0 : ℝ) < 2) (pow_pos widthConstant_pos 7)).trans_le (le_max_left _ _)

/-- The checked common window lies within a single two-sided absolute
polynomial envelope, uniformly over all constituent factor ranks. -/
theorem uniform_window_polynomial_bounds (n : ℕ) :
    lowerConstant / ((n : ℝ) + 1) ^ 715 ≤ uniformLo n ∧
    uniformHi n ≤ upperConstant * ((n : ℝ) + 1) ^ 715 := by
  let x : ℝ := (n : ℝ) + 1
  have xOne : 1 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have xPositive : 0 < x := zero_lt_one.trans_le xOne
  have powerLe : x ^ 102 ≤ x ^ 715 := pow_le_pow_right₀ xOne (by decide)
  have widthPower : uniformWidth n ^ 7 = widthConstant ^ 7 / x ^ 714 := by
    change (widthConstant / x ^ 102) ^ 7 = _
    rw [div_pow, ← pow_mul]
  have gaussianWidth : gaussianNormFloor (uniformWidth n) = widthConstant * minConstant / x ^ 102 := by
    change widthConstant / x ^ 102 * minConstant = _
    ring
  have lowPeel : 1 / (4 * (2 * x / uniformWidth n ^ 7)) =
      (widthConstant ^ 7 / 8) / x ^ 715 := by
    rw [widthPower, show (715 : ℕ) = 714 + 1 by decide, pow_add, pow_one]
    field_simp [xPositive.ne', widthConstant_pos.ne']
    ring
  have highPeel : 2 * x / uniformWidth n ^ 7 = (2 / widthConstant ^ 7) * x ^ 715 := by
    rw [widthPower, show (715 : ℕ) = 714 + 1 by decide, pow_add, pow_one]
    field_simp [xPositive.ne', widthConstant_pos.ne']
  have lowStop : projectionFactor ^ 8192 * gaussianNormFloor (uniformWidth n) =
      (projectionFactor ^ 8192 * widthConstant * minConstant) / x ^ 102 := by
    rw [gaussianWidth]
    ring
  have highStop : 8193 / gaussianNormFloor (uniformWidth n) =
      (8193 / (widthConstant * minConstant)) * x ^ 102 := by
    rw [gaussianWidth]
    field_simp [xPositive.ne', widthConstant_pos.ne', minConstant_pos.ne']
  have lowStopPos : 0 ≤ projectionFactor ^ 8192 * widthConstant * minConstant :=
    (mul_pos (mul_pos (pow_pos lossConstant_pos _) widthConstant_pos) minConstant_pos).le
  have highStopPos : 0 ≤ 8193 / (widthConstant * minConstant) :=
    div_nonneg (by norm_num) (mul_pos widthConstant_pos minConstant_pos).le
  constructor
  · change lowerConstant / x ^ 715 ≤ min (1 / (4 * (2 * x / uniformWidth n ^ 7)))
      (projectionFactor ^ 8192 * gaussianNormFloor (uniformWidth n))
    rw [lowPeel, lowStop]
    apply le_min
    · exact div_le_div_of_nonneg_right (min_le_left _ _) (pow_nonneg xPositive.le _)
    · exact (div_le_div_of_nonneg_right (min_le_right _ _) (pow_nonneg xPositive.le _)).trans
        (div_le_div_of_nonneg_left lowStopPos (pow_pos xPositive _) powerLe)
  · change max (2 * x / uniformWidth n ^ 7) (8193 / gaussianNormFloor (uniformWidth n)) ≤
      upperConstant * x ^ 715
    rw [highPeel, highStop]
    apply max_le
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg xPositive.le _)
    · exact (mul_le_mul_of_nonneg_left powerLe highStopPos).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg xPositive.le _))

/-- The absolute constant in the uniform cross-factor ratio. -/
def ratioConstant : ℝ := upperConstant / lowerConstant

theorem ratioConstant_pos : 0 < ratioConstant := div_pos upperConstant_pos lowerConstant_pos

/-- Equation (15)'s scalar bound for the actual common window. -/
theorem uniform_window_ratio_le_poly (n : ℕ) :
    uniformHi n / uniformLo n ≤ ratioConstant * ((n : ℝ) + 1) ^ 1430 := by
  let x : ℝ := (n : ℝ) + 1
  have xPositive : 0 < x := by dsimp [x]; positivity
  obtain ⟨lo, hi⟩ := uniform_window_polynomial_bounds n
  have rawLoPositive : 0 < lowerConstant / x ^ 715 := div_pos lowerConstant_pos (pow_pos xPositive _)
  have loPositive : 0 < uniformLo n := rawLoPositive.trans_le lo
  calc
    _ ≤ (upperConstant * x ^ 715) / uniformLo n := div_le_div_of_nonneg_right hi loPositive.le
    _ ≤ (upperConstant * x ^ 715) / (lowerConstant / x ^ 715) :=
      div_le_div_of_nonneg_left (mul_nonneg upperConstant_pos.le (pow_nonneg xPositive.le _))
        rawLoPositive lo
    _ = _ := by
      change (upperConstant * x ^ 715) / (lowerConstant / x ^ 715) = ratioConstant * x ^ 1430
      rw [ratioConstant, show (1430 : ℕ) = 715 + 715 by decide, pow_add]
      field_simp [xPositive.ne', lowerConstant_pos.ne']

/-- The absolute coefficient for the final unsquared Seysen bound. -/
def finalScalarConstant : ℝ := 4 * ratioConstant * 2 ^ 1440

theorem finalScalarConstant_pos : 0 < finalScalarConstant := by
  unfold finalScalarConstant
  exact mul_pos (mul_pos (by norm_num) ratioConstant_pos) (by positivity)

/-- The concrete scalar consequence of the source's QR/shear
prefactor, for a positive ambient integer rank. -/
theorem qr_prefactor_mul_uniform_ratio_le (n : ℕ) (positive : 0 < n) :
    (4 * (n : ℝ) * ((n : ℝ) + 1) ^ 10) * (uniformHi n / uniformLo n) ≤
      finalScalarConstant * (n : ℝ) ^ 1441 := by
  let x : ℝ := (n : ℝ) + 1
  have nOne : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast positive
  have xLe : x ≤ 2 * (n : ℝ) := by dsimp [x]; linarith only [nOne]
  have xNonneg : 0 ≤ x := by dsimp [x]; positivity
  calc
    _ ≤ (4 * (n : ℝ) * x ^ 10) * (ratioConstant * x ^ 1430) :=
      mul_le_mul_of_nonneg_left (uniform_window_ratio_le_poly n) (by positivity)
    _ = (4 * ratioConstant) * ((n : ℝ) * x ^ 1440) := by
      rw [show (1440 : ℕ) = 10 + 1430 by decide, pow_add]
      ac_rfl
    _ ≤ (4 * ratioConstant) * ((n : ℝ) * (2 * (n : ℝ)) ^ 1440) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xNonneg xLe _) (Nat.cast_nonneg _))
        (mul_nonneg (by norm_num) ratioConstant_pos.le)
    _ = _ := by
      rw [mul_pow, finalScalarConstant, show (1441 : ℕ) = 1 + 1440 by decide, pow_add, pow_one]
      ac_rfl

end KiwiLean.R189.CoarseExponentArithmetic
