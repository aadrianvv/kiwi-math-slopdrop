import KiwiLean.R189.SharpRadiusBudget

/-!
# R189 small peels: the sharp common polynomial-logarithmic scale

The lower width (a_eta n^{-2}(log(n+2))^{-1/eta})
becomes two useful budgets: (1/σ) at the bounded-rank stop, and
(sqrt h,σ^{-1-eta}) at the two-peel shell. The latter has
literal exponent (5/2+2eta), with the actual logarithmic power.
-/

noncomputable section

open KiwiLean.R189.SharpPeelScales KiwiLean.R189.SharpRadiusBudget

namespace KiwiLean.R189.SharpScaleEnvelope

/-- The positive coefficient in the proven sharp lower radius. -/
def radiusCoefficient (β : ℝ) : ℝ := Real.exp (-2) * startLogConstant β

theorem radiusCoefficient_pos (β : ℝ) : 0 < radiusCoefficient β :=
  mul_pos (Real.exp_pos _) (startLogConstant_pos β)

/-- The common width-free factor in T of SMALL-PEELS §2.3. -/
def sharpProfile (β : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (5 / 2 + 2 * β) * (Real.log ((n : ℝ) + 2)) ^ ((1 + β) / β)

private theorem log_rank_least_one {n : ℕ} (nPositive : 0 < n) :
    1 ≤ Real.log ((n : ℝ) + 2) := by
  have nOne : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast nPositive
  have c := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
    (show (3 : ℝ) ≤ (n : ℝ) + 2 by linarith only [nOne])
  linarith only [c, Real.log_three_gt_d9]

theorem sharpProfile_one_le {β : ℝ} (βPositive : 0 < β) {n : ℕ} (nPositive : 0 < n) :
    1 ≤ sharpProfile β n := by
  have nOne : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast nPositive
  have a : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 2 + 2 * β) :=
    Real.one_le_rpow nOne (by linarith only [βPositive])
  have b : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ ((1 + β) / β) :=
    Real.one_le_rpow (log_rank_least_one nPositive)
      (div_nonneg (by linarith only [βPositive]) βPositive.le)
  calc
    (1 : ℝ) = 1 * 1 := (one_mul _).symm
    _ ≤ _ := mul_le_mul a b zero_le_one (zero_le_one.trans a)

/-- The exact (sqrt h,σ^{-1-eta}) envelope from the
actual sharp eligible radius. -/
theorem sharpEligible_peel_scale_le {β σ : ℝ} (βPositive : 0 < β) {h n : ℕ}
    (nPositive : 0 < n) (rankBudget : h ≤ n) (allowed : SharpEligible β n h σ) :
    Real.sqrt (h : ℝ) * σ ^ (-1 - β) ≤
      radiusCoefficient β ^ (-1 - β) * sharpProfile β n := by
  let x : ℝ := n
  let u := Real.log (x + 2)
  let c := radiusCoefficient β
  let a := c * u ^ (-1 / β) / x ^ 2
  have xPositive : 0 < x := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast nPositive
  have uPositive : 0 < u := zero_lt_one.trans_le (log_rank_least_one nPositive)
  have cPositive : 0 < c := radiusCoefficient_pos β
  have aPositive : 0 < a := div_pos (mul_pos cPositive (Real.rpow_pos_of_pos uPositive _)) (pow_pos xPositive _)
  have aLe : a ≤ σ := sharpEligible_lower_log βPositive nPositive allowed
  have powerLe := Real.rpow_le_rpow_of_nonpos aPositive aLe
    (show -1 - β ≤ 0 by linarith only [βPositive])
  have envelopeEq :
      a ^ (-1 - β) = c ^ (-1 - β) * u ^ ((1 + β) / β) * x ^ (2 + 2 * β) := by
    unfold a
    rw [Real.div_rpow (mul_nonneg cPositive.le (Real.rpow_nonneg uPositive.le _))
      (pow_nonneg xPositive.le _), Real.mul_rpow cPositive.le (Real.rpow_nonneg uPositive.le _),
      ← Real.rpow_mul uPositive.le, ← Real.rpow_natCast x 2, ← Real.rpow_mul xPositive.le,
      div_eq_mul_inv, ← Real.rpow_neg xPositive.le]
    have logExponent : (-1 / β) * (-1 - β) = (1 + β) / β := by
      field_simp [βPositive.ne']
      ring
    have rankExponent : -((2 : ℕ) * (-1 - β)) = (2 + 2 * β : ℝ) := by push_cast; ring
    rw [logExponent, rankExponent]
  have rootLe : Real.sqrt (h : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt (by
    change (h : ℝ) ≤ (n : ℝ)
    exact_mod_cast rankBudget)
  calc
    _ ≤ Real.sqrt x * a ^ (-1 - β) :=
      mul_le_mul rootLe powerLe (Real.rpow_nonneg (aPositive.trans_le aLe).le _) (Real.sqrt_nonneg _)
    _ = c ^ (-1 - β) * ((x ^ (1 / 2 : ℝ) * x ^ (2 + 2 * β)) * u ^ ((1 + β) / β)) := by
      rw [envelopeEq, Real.sqrt_eq_rpow]
      ring
    _ = _ := by
      rw [← Real.rpow_add xPositive, show (1 / 2 : ℝ) + (2 + 2 * β) = 5 / 2 + 2 * β by ring]
      rfl

/-- The bounded-rank stopping cost (σ^{-1}) fits the same profile
using an explicit dimension-independent coefficient. -/
theorem sharpEligible_inverse_scale_le {β σ : ℝ} (βPositive : 0 < β) {h n : ℕ}
    (nPositive : 0 < n) (allowed : SharpEligible β n h σ) :
    σ⁻¹ ≤ (radiusCoefficient β)⁻¹ * sharpProfile β n := by
  let x : ℝ := n
  let u := Real.log (x + 2)
  let c := radiusCoefficient β
  let a := c * u ^ (-1 / β) / x ^ 2
  have xPositive : 0 < x := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast nPositive
  have uOne : 1 ≤ u := log_rank_least_one nPositive
  have uPositive : 0 < u := zero_lt_one.trans_le uOne
  have cPositive : 0 < c := radiusCoefficient_pos β
  have aPositive : 0 < a := div_pos (mul_pos cPositive (Real.rpow_pos_of_pos uPositive _)) (pow_pos xPositive _)
  have aLe : a ≤ σ := sharpEligible_lower_log βPositive nPositive allowed
  have inverseLe : σ⁻¹ ≤ a⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le aPositive aLe
  have inverseEq : a⁻¹ = c⁻¹ * (x ^ 2 * u ^ (1 / β)) := by
    unfold a
    rw [inv_div, div_eq_mul_inv, mul_inv_rev, ← Real.rpow_neg uPositive.le, neg_div, neg_neg]
    ring
  have rankPower : x ^ 2 ≤ x ^ (5 / 2 + 2 * β) := by
    have xOne : 1 ≤ x := by
      change (1 : ℝ) ≤ (n : ℝ)
      exact_mod_cast nPositive
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le xOne (by linarith only [βPositive])
  have logPower : u ^ (1 / β) ≤ u ^ ((1 + β) / β) :=
    Real.rpow_le_rpow_of_exponent_le uOne
      (div_le_div_of_nonneg_right (by linarith only [βPositive]) βPositive.le)
  have productLe : x ^ 2 * u ^ (1 / β) ≤ sharpProfile β n :=
    mul_le_mul rankPower logPower (Real.rpow_nonneg uPositive.le _)
      (Real.rpow_nonneg xPositive.le _)
  exact inverseLe.trans (inverseEq.trans_le (mul_le_mul_of_nonneg_left productLe
    (inv_nonneg.mpr cPositive.le)))

end KiwiLean.R189.SharpScaleEnvelope
