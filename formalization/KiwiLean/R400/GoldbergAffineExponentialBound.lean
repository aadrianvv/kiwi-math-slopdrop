import KiwiLean.R400.GoldbergCubicApproximation

/-!
# R400 §4, second case: the exact .166 and .2 error budgets

The source's cubic contribution is ≤.153. For the remaining terms,
truncate the exponential at degree five and use Mathlib's exact
sixth-order remainder. The three explicit higher monomials and the
analytic remainder sum to <.013. A further exponent perturbation of
norm <.025 still leaves a strict total error <1/5.
-/

open Complex

namespace KiwiLean.R400

private noncomputable def expThroughFive (u : ℂ) : ℂ :=
  1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120

private theorem expThroughFive_error {u : ℂ} (small : ‖u‖ ≤ 1) :
    ‖Complex.exp u - expThroughFive u‖ ≤ (7 / 4320 : ℝ) * ‖u‖ ^ 6 := by
  have tail := Complex.exp_bound (n := 6) small (by norm_num)
  have truncated : (∑ i ∈ Finset.range 6, u ^ i / (i.factorial : ℂ)) = expThroughFive u := by
    norm_num [expThroughFive, Finset.sum_range_succ, Nat.factorial]
  rw [truncated] at tail
  norm_num [Nat.factorial] at tail
  simpa only [mul_comm] using tail

private theorem norm_monomial_le {c : ℝ} {z : ℂ} (inDisk : ‖z‖ ≤ 1) (n : ℕ) :
    ‖(c : ℂ) * z ^ n‖ ≤ |c| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_pow]
  exact mul_le_of_le_one_right (abs_nonneg c) (pow_le_one₀ (norm_nonneg _) inDisk)

/-- On the unit disk the actual adjusted exponential has error < .166,
with exactly the source's correction y, even before adding the small
higher Taylor terms of L. -/
theorem goldberg_affine_exp_error_lt_166 {x : ℝ} (nonnegative : 0 ≤ x)
    (upper : x ≤ 27 / 50) {z : ℂ} (inDisk : ‖z‖ ≤ 1) :
    ‖(1 + (goldbergAffineY x : ℂ) * z) * Complex.exp (-((x : ℂ) * z)) - 1‖ < 83 / 500 := by
  let y := goldbergAffineY x
  obtain ⟨yLower, yUpper, ⟨dNonneg, dBound⟩, ⟨bNonneg, bBound⟩, cubicRel⟩ :=
    goldbergAffineY_bounds nonnegative upper
  change x / 2 ≤ y at yLower
  change y ≤ x at yUpper
  change 0 ≤ x - y at dNonneg
  change x - y ≤ 46 / 1000 at dBound
  change 0 ≤ x * y - x ^ 2 / 2 at bNonneg
  change x * y - x ^ 2 / 2 ≤ 122 / 1000 at bBound
  change -(x ^ 3 / 6) + y * x ^ 2 / 2 = x - y at cubicRel
  have yNonneg : 0 ≤ y := by linarith
  let u : ℂ := (x : ℂ) * z
  let v : ℂ := (y : ℂ) * z
  let E : ℂ := expThroughFive (-u)
  let P : ℂ := ((x - y : ℝ) : ℂ) * z ^ 3 -
    ((x * y - x ^ 2 / 2 : ℝ) : ℂ) * z ^ 2 - ((x - y : ℝ) : ℂ) * z
  let c4 : ℝ := x ^ 4 / 24 - y * x ^ 3 / 6
  let c5 : ℝ := -(x ^ 5 / 120) + y * x ^ 4 / 24
  let c6 : ℝ := y * x ^ 5 / 120
  have PBound : ‖P‖ ≤ 153 / 1000 :=
    goldbergCubic_norm_le dNonneg dBound bNonneg bBound inDisk
  have c4Bound : |c4| ≤ 3 * x ^ 4 / 24 := by
    have lower := mul_le_mul_of_nonneg_left yLower (pow_nonneg nonnegative 3)
    have upper := mul_le_mul_of_nonneg_left yUpper (pow_nonneg nonnegative 3)
    have sign : c4 ≤ 0 := by dsimp [c4]; nlinarith
    rw [abs_of_nonpos sign]
    dsimp [c4]
    nlinarith
  have c5Bound : |c5| ≤ 4 * x ^ 5 / 120 := by
    have lower := mul_le_mul_of_nonneg_left yLower (pow_nonneg nonnegative 4)
    have upper := mul_le_mul_of_nonneg_left yUpper (pow_nonneg nonnegative 4)
    have sign : 0 ≤ c5 := by dsimp [c5]; nlinarith
    rw [abs_of_nonneg sign]
    dsimp [c5]
    nlinarith
  have c6Bound : |c6| ≤ x ^ 6 / 120 := by
    have upper := mul_le_mul_of_nonneg_left yUpper (pow_nonneg nonnegative 5)
    have sign : 0 ≤ c6 := by dsimp [c6]; positivity
    rw [abs_of_nonneg sign]
    dsimp [c6]
    nlinarith
  have expansion : (1 + v) * E - 1 =
      P + (c4 : ℂ) * z ^ 4 + (c5 : ℂ) * z ^ 5 - (c6 : ℂ) * z ^ 6 := by
    have cubicComplex := congrArg Complex.ofReal cubicRel
    dsimp [v, E, expThroughFive, u, P, c4, c5, c6]
    push_cast at cubicComplex ⊢
    linear_combination z ^ 3 * cubicComplex
  have polynomialBound :
      ‖(1 + v) * E - 1‖ ≤ 153 / 1000 + 3 * x ^ 4 / 24 + 4 * x ^ 5 / 120 + x ^ 6 / 120 := by
    rw [expansion]
    calc
      _ ≤ ‖P + (c4 : ℂ) * z ^ 4 + (c5 : ℂ) * z ^ 5‖ + ‖(c6 : ℂ) * z ^ 6‖ := norm_sub_le _ _
      _ ≤ ‖P + (c4 : ℂ) * z ^ 4‖ + ‖(c5 : ℂ) * z ^ 5‖ + ‖(c6 : ℂ) * z ^ 6‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖P‖ + ‖(c4 : ℂ) * z ^ 4‖ + ‖(c5 : ℂ) * z ^ 5‖ + ‖(c6 : ℂ) * z ^ 6‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ _ := add_le_add
        (add_le_add (add_le_add PBound ((norm_monomial_le inDisk _).trans c4Bound))
          ((norm_monomial_le inDisk _).trans c5Bound))
        ((norm_monomial_le inDisk _).trans c6Bound)
  have uSmall : ‖u‖ ≤ x := by
    dsimp [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nonnegative]
    exact mul_le_of_le_one_right nonnegative inDisk
  have vSmall : ‖v‖ ≤ y := by
    dsimp [v]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg yNonneg]
    exact mul_le_of_le_one_right yNonneg inDisk
  have oneVSmall : ‖1 + v‖ ≤ 1 + x := by
    have bump := norm_add_le (1 : ℂ) v
    rw [norm_one] at bump
    exact bump.trans (add_le_add le_rfl (vSmall.trans yUpper))
  have expError : ‖Complex.exp (-u) - E‖ ≤ (7 / 4320 : ℝ) * x ^ 6 := by
    have small : ‖-u‖ ≤ 1 := by rw [norm_neg]; linarith
    have first := expThroughFive_error small
    rw [norm_neg] at first
    exact first.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) uSmall _)
      (by norm_num))
  change ‖(1 + v) * Complex.exp (-u) - 1‖ < 83 / 500
  calc
    _ = ‖((1 + v) * E - 1) + (1 + v) * (Complex.exp (-u) - E)‖ := by congr 1; ring
    _ ≤ ‖(1 + v) * E - 1‖ + ‖1 + v‖ * ‖Complex.exp (-u) - E‖ := by
      rw [← norm_mul]
      exact norm_add_le _ _
    _ ≤ (153 / 1000 + 3 * x ^ 4 / 24 + 4 * x ^ 5 / 120 + x ^ 6 / 120) +
        (1 + x) * ((7 / 4320 : ℝ) * x ^ 6) :=
      add_le_add polynomialBound (mul_le_mul oneVSmall expError (norm_nonneg _) (by positivity))
    _ ≤ (153 / 1000 + 3 * (27 / 50 : ℝ) ^ 4 / 24 + 4 * (27 / 50 : ℝ) ^ 5 / 120 +
        (27 / 50 : ℝ) ^ 6 / 120) + (1 + 27 / 50) * ((7 / 4320 : ℝ) * (27 / 50 : ℝ) ^ 6) := by
      gcongr
    _ < _ := by norm_num

/-- The small analytic Taylor remainder can perturb the second
exponential without exceeding the strict 1/5 contradiction threshold. -/
theorem goldberg_perturb_affine_error_lt_fifth {P E : ℂ} (baseError : ‖P - 1‖ < 83 / 500)
    (tailError : ‖E‖ < 1 / 40) :
    ‖P * Complex.exp (-E) - 1‖ < 1 / 5 := by
  have normP : ‖P‖ ≤ 583 / 500 := by
    calc
      _ = ‖(P - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖P - 1‖ + 1 := by simpa only [norm_one] using norm_add_le (P - 1) (1 : ℂ)
      _ ≤ _ := by linarith
  have perturb : ‖Complex.exp (-E) - 1‖ ≤ 41 / 1600 := by
    have normSmall : ‖-E‖ ≤ 1 := by rw [norm_neg]; linarith
    have remainder := Complex.norm_exp_sub_one_sub_id_le normSmall
    have E2 := pow_le_pow_left₀ (norm_nonneg E) tailError.le 2
    rw [norm_neg] at remainder
    calc
      _ = ‖(Complex.exp (-E) - 1 - (-E)) + (-E)‖ := by rw [sub_add_cancel]
      _ ≤ ‖Complex.exp (-E) - 1 - (-E)‖ + ‖-E‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_neg]; linarith
  calc
    _ = ‖(P - 1) + P * (Complex.exp (-E) - 1)‖ := by congr 1; ring
    _ ≤ ‖P - 1‖ + ‖P‖ * ‖Complex.exp (-E) - 1‖ := by
      rw [← norm_mul]
      exact norm_add_le _ _
    _ < (83 / 500 : ℝ) + (583 / 500) * (41 / 1600) :=
      add_lt_add_of_lt_of_le baseError (mul_le_mul normP perturb (norm_nonneg _) (by norm_num))
    _ < _ := by norm_num

end KiwiLean.R400
