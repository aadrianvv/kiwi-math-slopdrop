import KiwiLean.R189.SharpScaleEnvelope

/-!
# R189 small peels: the final deterministic exponent algebra

Given a common sharp window T = K n^(5/2+2β) log(n+2)^((1+β)/β),
the shear prefactor 4n(n+1)^10 times T² yields
n^(16+4β) log(n+2)^(2(1+β)/β). With
β = min(1/10,ε/8), the fixed logarithmic power is absorbed in the
remaining ε/2. This is purely scalar: it assumes neither the sharp
peeling theorem nor reverse Minkowski.
-/

noncomputable section

open KiwiLean.R189.SharpScaleEnvelope

namespace KiwiLean.R189.SharpExponentArithmetic

/-- The literal shear prefactor applied to the square of the actual
sharp profile, with the precise log and polynomial exponents. -/
theorem sharp_shear_scalar_le_polylog {β K : ℝ}
    {n : ℕ} (nPositive : 0 < n) :
    (4 * (n : ℝ) * ((n : ℝ) + 1) ^ 10) * (K * sharpProfile β n) ^ 2 ≤
      (4 * (2 : ℝ) ^ 10 * K ^ 2) * (n : ℝ) ^ (16 + 4 * β) *
        (Real.log ((n : ℝ) + 2)) ^ (2 * ((1 + β) / β)) := by
  let x : ℝ := n
  let u := Real.log (x + 2)
  have xPositive : 0 < x := by change (0 : ℝ) < (n : ℝ); exact_mod_cast nPositive
  have xOne : 1 ≤ x := by change (1 : ℝ) ≤ (n : ℝ); exact_mod_cast nPositive
  have uPositive : 0 < u := Real.log_pos (by linarith only [xOne])
  have nPlusLe : x + 1 ≤ 2 * x := by linarith only [xOne]
  have tenPower : (x + 1) ^ 10 ≤ (2 * x) ^ 10 :=
    pow_le_pow_left₀ (by positivity : 0 ≤ x + 1) nPlusLe 10
  have profileSquare : (sharpProfile β n) ^ 2 = x ^ (5 + 4 * β) * u ^ (2 * ((1 + β) / β)) := by
    change (x ^ (5 / 2 + 2 * β) * u ^ ((1 + β) / β)) ^ 2 = _
    rw [mul_pow, ← Real.rpow_mul_natCast xPositive.le, ← Real.rpow_mul_natCast uPositive.le,
      show (5 / 2 + 2 * β) * (2 : ℕ) = (5 + 4 * β : ℝ) by push_cast; ring,
      show ((1 + β) / β) * (2 : ℕ) = 2 * ((1 + β) / β) by push_cast; ring]
  have firstPowers : x * x ^ 10 = x ^ 11 := (pow_succ' x 10).symm
  have exponentSum : x ^ 11 * x ^ (5 + 4 * β) = x ^ (16 + 4 * β) := by
    rw [← Real.rpow_natCast x 11, ← Real.rpow_add xPositive,
      show (11 : ℕ) + (5 + 4 * β) = (16 + 4 * β : ℝ) by push_cast; ring]
  have prefactor : 4 * x * (x + 1) ^ 10 ≤ 4 * x * (2 * x) ^ 10 :=
    mul_le_mul_of_nonneg_left tenPower (mul_nonneg (by norm_num) xPositive.le)
  calc
    _ ≤ (4 * x * (2 * x) ^ 10) * (K * sharpProfile β n) ^ 2 :=
      mul_le_mul_of_nonneg_right prefactor (sq_nonneg _)
    _ = (4 * (2 : ℝ) ^ 10 * K ^ 2) * ((x * x ^ 10) * x ^ (5 + 4 * β)) *
        u ^ (2 * ((1 + β) / β)) := by
      rw [mul_pow (2 : ℝ), mul_pow K, profileSquare]
      ac_rfl
    _ = _ := by rw [firstPowers, exponentSum]

/-- Any fixed positive power of log(n+2) is bounded by a positive
constant times any specified positive power of n, for n≥1. The
constant is exhibited by (a=δ/p) and log x≤x−1. -/
theorem exists_polylog_le_rank_power {p δ : ℝ} (pPositive : 0 < p) (δPositive : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      Real.log ((n : ℝ) + 2) ^ p ≤ C * (n : ℝ) ^ δ := by
  let a := δ / p
  have aPositive : 0 < a := div_pos δPositive pPositive
  have aPower : a * p = δ := div_mul_cancel₀ _ pPositive.ne'
  have coeffPositive : 0 < (1 / a) ^ p := Real.rpow_pos_of_pos (one_div_pos.mpr aPositive) _
  refine ⟨(1 / a) ^ p * (3 : ℝ) ^ δ, mul_pos coeffPositive (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro n nPositive
  let x : ℝ := n
  let y := x + 2
  have xOne : 1 ≤ x := by change (1 : ℝ) ≤ (n : ℝ); exact_mod_cast nPositive
  have yOne : 1 ≤ y := by dsimp only [y]; linarith only [xOne]
  have yPos := zero_lt_one.trans_le yOne
  have powerPos : 0 < y ^ a := Real.rpow_pos_of_pos yPos _
  have logLe : Real.log y ≤ y ^ a / a := (le_div_iff₀ aPositive).mpr (by
    have elementary := Real.log_le_sub_one_of_pos powerPos
    rw [Real.log_rpow yPos, mul_comm a] at elementary
    linarith only [elementary])
  have yLe : y ≤ 3 * x := by dsimp only [y]; linarith only [xOne]
  calc
    _ ≤ (y ^ a / a) ^ p := Real.rpow_le_rpow (Real.log_nonneg yOne) logLe pPositive.le
    _ = (1 / a) ^ p * y ^ δ := by
      rw [div_eq_mul_inv, Real.mul_rpow powerPos.le (inv_nonneg.mpr aPositive.le),
        ← Real.rpow_mul yPos.le, aPower, one_div, mul_comm]
    _ ≤ (1 / a) ^ p * (3 * x) ^ δ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow yPos.le yLe δPositive.le) coeffPositive.le
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (zero_le_one.trans xOne), mul_assoc]

/-- Source choice which leaves at least ε/2 for the logarithm. -/
def betaForEpsilon (ε : ℝ) : ℝ := min (1 / 10) (ε / 8)

theorem betaForEpsilon_pos {ε : ℝ} (positive : 0 < ε) : 0 < betaForEpsilon ε :=
  lt_min (by norm_num) (div_pos positive (by norm_num))

theorem betaForEpsilon_le_tenth (ε : ℝ) : betaForEpsilon ε ≤ 1 / 10 := min_le_left _ _

/-- The final exact scalar (n^{16+epsilon}) inequality. K can be
the β,h₀ coefficient of SharpEndpointWindow, with h₀ chosen only
after β as in the source. -/
theorem exists_sharp_shear_scalar_epsilon_bound {ε K : ℝ} (εPositive : 0 < ε) (KPositive : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (4 * (n : ℝ) * ((n : ℝ) + 1) ^ 10) * (K * sharpProfile (betaForEpsilon ε) n) ^ 2 ≤
        C * (n : ℝ) ^ (16 + ε) := by
  let β := betaForEpsilon ε
  let p := 2 * ((1 + β) / β)
  let δ := ε / 2
  let k := 4 * (2 : ℝ) ^ 10 * K ^ 2
  have βPositive : 0 < β := betaForEpsilon_pos εPositive
  have pPositive : 0 < p := mul_pos (by norm_num) (div_pos (by linarith only [βPositive]) βPositive)
  have δPositive : 0 < δ := div_pos εPositive (by norm_num)
  have kPositive : 0 < k := mul_pos (mul_pos (by norm_num) (by norm_num)) (pow_pos KPositive _)
  have βSmall : β ≤ ε / 8 := min_le_right _ _
  have expLe : 16 + 4 * β + δ ≤ 16 + ε := by dsimp only [δ]; linarith only [βSmall]
  obtain ⟨c, cPositive, absorbed⟩ := exists_polylog_le_rank_power pPositive δPositive
  refine ⟨k * c, mul_pos kPositive cPositive, ?_⟩
  intro n nPositive
  let x : ℝ := n
  have xPositive : 0 < x := by change (0 : ℝ) < (n : ℝ); exact_mod_cast nPositive
  have xOne : 1 ≤ x := by change (1 : ℝ) ≤ (n : ℝ); exact_mod_cast nPositive
  calc
    _ ≤ k * x ^ (16 + 4 * β) * (Real.log (x + 2)) ^ p :=
      sharp_shear_scalar_le_polylog nPositive
    _ ≤ k * x ^ (16 + 4 * β) * (c * x ^ δ) :=
      mul_le_mul_of_nonneg_left (absorbed n nPositive)
        (mul_nonneg kPositive.le (Real.rpow_nonneg xPositive.le _))
    _ = (k * c) * x ^ (16 + 4 * β + δ) := by
      calc
        _ = (k * c) * (x ^ (16 + 4 * β) * x ^ δ) := by ac_rfl
        _ = _ := by rw [← Real.rpow_add xPositive]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le xOne expLe)
      (mul_nonneg kPositive.le cPositive.le)

end KiwiLean.R189.SharpExponentArithmetic
