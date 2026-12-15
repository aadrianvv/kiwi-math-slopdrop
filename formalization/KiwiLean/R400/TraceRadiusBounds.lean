import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# R400 §1: certify the real trace cutoffs without floating point

The analytic radius estimates (BE (2.4), (1.5), and Theorem 1.3)
are kept as external premises wherever they are applied to a map.
Here we prove their exact real numerical consequences: a radius
at most 1/39 rules out trace at least 18, and the improved estimate
rules out trace 14 for either of the two corresponding count pairs.
-/

namespace KiwiLean.R400

/-- The annular lower-bound expression in BE (2.4). -/
noncomputable def traceBEAnnularRadius (traceMagnitude : ℕ) : ℝ :=
  Real.exp (-(Real.pi ^ 2 / Real.arcosh ((traceMagnitude : ℝ) / 2)))

/-- The improved BE (1.6) expression at the common trace-14 value
of A₀(4,1) and A₀(4,3). -/
noncomputable def traceFourteenImprovedRadius (q : ℕ) : ℝ :=
  let a := traceBEAnnularRadius 14
  a * (1 + Real.sqrt (1 - 16 * a ^ (2 * q))) ^ (2 / (q : ℝ))

private noncomputable def expTaylor8 (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 8, x ^ i / (i.factorial : ℝ)

/-- Scale the exponent by four to stay in Mathlib's unit-interval
Taylor estimate. The bounds are rational at each concrete input. -/
private theorem exp_lower_scaled (x : ℝ) (nonnegative : 0 ≤ x) :
    expTaylor8 x ^ (4 : ℕ) ≤ Real.exp (4 * x) := by
  rw [show 4 * x = ((4 : ℕ) : ℝ) * x by norm_num, Real.exp_nat_mul]
  apply pow_le_pow_left₀
  · exact Finset.sum_nonneg (fun i _ => div_nonneg (pow_nonneg nonnegative _) (by positivity))
  · exact Real.sum_le_exp_of_nonneg nonnegative 8

private theorem exp_upper_scaled (x : ℝ) (nonnegative : 0 ≤ x) (unit : x ≤ 1) :
    Real.exp (4 * x) ≤ (expTaylor8 x + x ^ 8 * (9 / 322560 : ℝ)) ^ (4 : ℕ) := by
  rw [show 4 * x = ((4 : ℕ) : ℝ) * x by norm_num, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  have bound := Real.exp_bound' (n := 8) nonnegative unit (by norm_num)
  norm_num [Nat.factorial, mul_div_assoc] at bound
  unfold expTaylor8
  rw [show (9 / 322560 : ℝ) = 1 / 35840 by norm_num]
  exact bound

private theorem exp_seven_halves_lt : Real.exp (7 / 2) < (39 : ℝ) := by
  have bound := exp_upper_scaled (7 / 8) (by norm_num) (by norm_num)
  norm_num [expTaylor8, Finset.sum_range_succ, Nat.factorial] at bound
  exact bound.trans_lt (by norm_num)

private theorem exp_twenty_sevenths_lt : Real.exp (20 / 7) < (179 / 10 : ℝ) := by
  have bound := exp_upper_scaled (5 / 7) (by norm_num) (by norm_num)
  norm_num [expTaylor8, Finset.sum_range_succ, Nat.factorial] at bound
  exact bound.trans_lt (by norm_num)

private theorem exp_twenty_one_eighths_lt : Real.exp (21 / 8) < (139 / 10 : ℝ) := by
  have bound := exp_upper_scaled (21 / 32) (by norm_num) (by norm_num)
  norm_num [expTaylor8, Finset.sum_range_succ, Nat.factorial] at bound
  exact bound.trans_lt (by norm_num)

private theorem exp_five_twenty_seven_over_two_hundred_gt :
    (1393 / 100 : ℝ) < Real.exp (527 / 200) := by
  have bound := exp_lower_scaled (527 / 800) (by norm_num)
  norm_num [expTaylor8, Finset.sum_range_succ, Nat.factorial] at bound
  exact lt_of_lt_of_le (by norm_num) bound

private theorem exp_three_seventy_seven_lt : Real.exp (377 / 100) < (1000 / 23 : ℝ) := by
  have bound := exp_upper_scaled (377 / 400) (by norm_num) (by norm_num)
  norm_num [expTaylor8, Finset.sum_range_succ, Nat.factorial] at bound
  exact bound.trans_lt (by norm_num)

private theorem exp_one_eighty_seven_gt : (125 / 3 : ℝ) < Real.exp (187 / 50) := by
  have bound := exp_lower_scaled (187 / 200) (by norm_num)
  norm_num [expTaylor8, Finset.sum_range_succ, Nat.factorial] at bound
  exact lt_of_lt_of_le (by norm_num) bound

/-- The explicit inequality π²/arcosh(9)<3.5 used at the trace 18 boundary. -/
theorem pi_sq_div_arcosh_nine_lt_seven_halves :
    Real.pi ^ 2 / Real.arcosh 9 < 7 / 2 := by
  have arcoshLower : (20 / 7 : ℝ) < Real.arcosh 9 := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_arcosh (by norm_num : (1 : ℝ) ≤ 9)]
    have sqrtLower : (89 / 10 : ℝ) < Real.sqrt (9 ^ 2 - 1) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    exact exp_twenty_sevenths_lt.trans (by linarith)
  have piSquareUpper : Real.pi ^ 2 < (10 : ℝ) :=
    (pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_nonneg (by decide : (2 : ℕ) ≠ 0)).trans (by norm_num)
  apply (div_lt_iff₀ (by linarith : 0 < Real.arcosh 9)).2
  linarith

/-- The exact trace cutoff obtained from the actual annular estimate
and the small-radius hypothesis. -/
theorem traceMagnitude_lt_eighteen_of_annular_estimate {ρ : ℝ} {m : ℕ}
    (small : ρ ≤ 1 / 39) (annular : traceBEAnnularRadius m ≤ ρ) : m < 18 := by
  by_contra! large
  have largeReal : (18 : ℝ) ≤ (m : ℝ) := by exact_mod_cast large
  have magnitude : (9 : ℝ) ≤ (m : ℝ) / 2 := by linarith
  have denominatorLower : Real.arcosh 9 ≤ Real.arcosh ((m : ℝ) / 2) :=
    (Real.arcosh_le_arcosh (by norm_num) (by linarith)).2 magnitude
  have quotient : Real.pi ^ 2 / Real.arcosh ((m : ℝ) / 2) < 7 / 2 := by
    have positiveNine : 0 < Real.arcosh 9 := Real.arcosh_pos (by norm_num)
    have positive : 0 < Real.arcosh ((m : ℝ) / 2) := positiveNine.trans_le denominatorLower
    have bound := (div_lt_iff₀ positiveNine).1 pi_sq_div_arcosh_nine_lt_seven_halves
    apply (div_lt_iff₀ positive).2
    exact bound.trans_le (mul_le_mul_of_nonneg_left denominatorLower (by norm_num))
  have threshold : (1 / 39 : ℝ) < Real.exp (-(7 / 2 : ℝ)) := by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos _)]
    exact exp_seven_halves_lt
  have stronger : (1 / 39 : ℝ) < traceBEAnnularRadius m :=
    threshold.trans (Real.exp_lt_exp.mpr (neg_lt_neg quotient))
  exact (not_lt_of_ge (annular.trans small)) stronger

theorem arcosh_seven_literal : Real.arcosh 7 = Real.log (7 + 4 * Real.sqrt 3) := by
  rw [Real.arcosh]
  congr 1
  have roots : Real.sqrt (7 ^ 2 - 1) = 4 * Real.sqrt 3 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt (by norm_num)]
    have root : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [roots]

/-- The rigorous interval for the common BE (1.5) value with trace 14. -/
theorem traceFourteenA0_bounds :
    (23 / 1000 : ℝ) < traceBEAnnularRadius 14 ∧ traceBEAnnularRadius 14 < 24 / 1000 := by
  have denominatorLower : (21 / 8 : ℝ) < Real.arcosh 7 := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_arcosh (by norm_num : (1 : ℝ) ≤ 7)]
    have sqrtLower : (69 / 10 : ℝ) < Real.sqrt (7 ^ 2 - 1) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    exact exp_twenty_one_eighths_lt.trans (by linarith)
  have denominatorUpper : Real.arcosh 7 < (527 / 200 : ℝ) := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_arcosh (by norm_num : (1 : ℝ) ≤ 7)]
    have sqrtUpper : Real.sqrt (7 ^ 2 - 1) < (693 / 100 : ℝ) :=
      (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact (by linarith : (7 : ℝ) + Real.sqrt (7 ^ 2 - 1) < 1393 / 100).trans
      exp_five_twenty_seven_over_two_hundred_gt
  have denominatorPositive : 0 < Real.arcosh 7 := by linarith
  have ratioUpper : Real.pi ^ 2 / Real.arcosh 7 < 377 / 100 := by
    apply (div_lt_iff₀ denominatorPositive).2
    have piSq := pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_nonneg (by decide : (2 : ℕ) ≠ 0)
    linarith
  have ratioLower : (187 / 50 : ℝ) < Real.pi ^ 2 / Real.arcosh 7 := by
    apply (lt_div_iff₀ denominatorPositive).2
    have piSq := pow_lt_pow_left₀ Real.pi_gt_d4 (by norm_num) (by decide : (2 : ℕ) ≠ 0)
    linarith
  change (23 / 1000 : ℝ) < Real.exp (-(Real.pi ^ 2 / Real.arcosh ((14 : ℕ) / 2 : ℝ))) ∧
    Real.exp (-(Real.pi ^ 2 / Real.arcosh ((14 : ℕ) / 2 : ℝ))) < 24 / 1000
  norm_num only [Nat.cast_ofNat, show ((14 : ℝ) / 2) = 7 by norm_num]
  constructor
  · have threshold : (23 / 1000 : ℝ) < Real.exp (-(377 / 100 : ℝ)) := by
      rw [Real.exp_neg, show (23 / 1000 : ℝ) = (1000 / 23 : ℝ)⁻¹ by norm_num,
        inv_lt_inv₀ (by positivity) (Real.exp_pos _)]
      exact exp_three_seventy_seven_lt
    exact threshold.trans (Real.exp_lt_exp.mpr (neg_lt_neg ratioUpper))
  · have threshold : Real.exp (-(187 / 50 : ℝ)) < (3 / 125 : ℝ) := by
      rw [Real.exp_neg, show (3 / 125 : ℝ) = (125 / 3 : ℝ)⁻¹ by norm_num,
        inv_lt_inv₀ (Real.exp_pos _) (by positivity)]
      exact exp_one_eighty_seven_gt
    exact (Real.exp_lt_exp.mpr (neg_lt_neg ratioLower)).trans threshold

private theorem traceFourteen_rational_threshold :
    (1 / 39 : ℝ) < (23 / 1000 : ℝ) * (199 / 100 : ℝ) ^ ((2 : ℝ) / 7) := by
  apply (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (show (7 : ℕ) ≠ 0 by decide)).1
  rw [mul_pow]
  have exactPower : ((199 / 100 : ℝ) ^ ((2 : ℝ) / 7)) ^ (7 : ℕ) = (199 / 100 : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast _ 7, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [exactPower]
  norm_num

/-- The stronger inequality rules out the trace-14 rows whenever
the number q of distinct marks is between 1 and 7. -/
theorem traceFourteenImprovedRadius_gt_one_over_thirty_nine {q : ℕ}
    (positive : 0 < q) (atMostSeven : q ≤ 7) :
    (1 / 39 : ℝ) < traceFourteenImprovedRadius q := by
  let a := traceBEAnnularRadius 14
  have lower : (23 / 1000 : ℝ) < a := traceFourteenA0_bounds.1
  have upper : a < 24 / 1000 := traceFourteenA0_bounds.2
  have aNonnegative : 0 ≤ a := by linarith
  have powerUpper : a ^ (2 * q) ≤ (24 / 1000 : ℝ) ^ (2 : ℕ) :=
    (pow_le_pow_of_le_one aNonnegative (by linarith) (by omega : (2 : ℕ) ≤ 2 * q)).trans
      (pow_le_pow_left₀ aNonnegative upper.le _)
  have squareRootLower : (99 / 100 : ℝ) < Real.sqrt (1 - 16 * a ^ (2 * q)) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have baseLower : (199 / 100 : ℝ) ≤ 1 + Real.sqrt (1 - 16 * a ^ (2 * q)) := by linarith
  have exponentLower : (2 / 7 : ℝ) ≤ 2 / (q : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast positive) (by exact_mod_cast atMostSeven)
  have factorLower :
      (199 / 100 : ℝ) ^ (2 / 7 : ℝ) ≤
        (1 + Real.sqrt (1 - 16 * a ^ (2 * q))) ^ (2 / (q : ℝ)) := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) exponentLower).trans
      (Real.rpow_le_rpow (by norm_num) baseLower (by positivity))
  exact traceFourteen_rational_threshold.trans_le
    (mul_le_mul lower.le factorLower (by positivity) aNonnegative)

end KiwiLean.R400
