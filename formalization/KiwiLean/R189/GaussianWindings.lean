module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R189: Gaussian integral along a winding fibre

This is the longitudinal integral in R189 `PROOF.md` §2.2, equation (9).
A cell contributes its whole translated Gaussian, with no truncation of
the integer translates. Integrating over the unit parameter interval
covers k periods when the winding length is k times the fibre spacing.

The exchange of the sum and integral is proved on Lebesgue measure using
the finite sum of the integrals of the nonnegative terms. This file does
not group an ambient lattice into fibres or prove higher-dimensional
Poisson summation, the Gaussian mass contraction, or a Seysen bound.
-/

namespace KiwiLean.R189.GaussianWindings

open MeasureTheory Set intervalIntegral
open scoped ENNReal

/-- Sum all integer translates of a real function. -/
noncomputable def integerPeriodization (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℤ, f (x + (n : ℝ))

/-- A unit shift simply reindexes the entire set of windings. -/
theorem integerPeriodization_periodic (f : ℝ → ℝ) :
    Function.Periodic (integerPeriodization f) 1 := by
  intro x
  unfold integerPeriodization
  calc
    _ = ∑' n : ℤ, f (x + ((n + 1 : ℤ) : ℝ)) := by
      refine tsum_congr fun n => congrArg f ?_
      push_cast
      ring
    _ = _ := (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ => f (x + (n : ℝ)))

/-- Tonelli on one cell: the integral of the integer periodization of a
nonnegative integrable function is its integral over the line. The one-cell
integral is a genuine integrable Bochner integral, not a default value. -/
theorem integral_integerPeriodization_one_cell {f : ℝ → ℝ}
    (integrable : Integrable f) (nonnegative : ∀ x, 0 ≤ f x) :
    IntervalIntegrable (integerPeriodization f) volume 0 1 ∧
      (∫ x in (0 : ℝ)..(1 : ℝ), integerPeriodization f x) = ∫ x, f x := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let cellTerm (n : ℤ) (x : ℝ) : ℝ := f (x + n)
  have termsIntegrable (n : ℤ) : Integrable (cellTerm n) μ :=
    ((measurePreserving_add_right volume (n : ℝ)).integrable_comp_of_integrable integrable).restrict
  have termNonnegative (n : ℤ) (x : ℝ) : 0 ≤ cellTerm n x := nonnegative _
  -- Integer translates of the half-open cell partition the line.
  have cellSum : HasSum (fun n : ℤ => ∫ x, cellTerm n x ∂μ) (∫ x, f x) := by
    simpa only [integral_of_le zero_le_one, cellTerm, μ]
      using integrable.hasSum_intervalIntegral_comp_add_int
  -- Transfer that finite scalar sum to the extended norms required by Tonelli.
  have encode (n : ℤ) :
      ∫⁻ x, ‖cellTerm n x‖ₑ ∂μ = ENNReal.ofReal (∫ x, cellTerm n x ∂μ) := by
    simp_rw [Real.enorm_of_nonneg (termNonnegative n _)]
    exact (ofReal_integral_eq_lintegral_ofReal (termsIntegrable n)
      (ae_of_all _ (termNonnegative n))).symm
  have finiteBudget : (∑' n : ℤ, ∫⁻ x, ‖cellTerm n x‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [encode]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => integral_nonneg (termNonnegative n)) cellSum.summable]
    exact ENNReal.ofReal_ne_top
  have termMeas (n : ℤ) : AEStronglyMeasurable (cellTerm n) μ := (termsIntegrable n).1
  have actualIntegrable : Integrable (integerPeriodization f) μ := by
    refine ⟨(AEMeasurable.tsum (fun n => (termMeas n).aemeasurable)).aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖∑' n : ℤ, cellTerm n x‖ₑ ∂μ) < ∞
    calc
      _ ≤ ∫⁻ x, ∑' n : ℤ, ‖cellTerm n x‖ₑ ∂μ :=
        lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
      _ < ∞ := by rwa [lintegral_tsum (fun n => (termMeas n).enorm), lt_top_iff_ne_top]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 actualIntegrable, ?_⟩
  rw [integral_of_le zero_le_one]
  change (∫ x, ∑' n : ℤ, cellTerm n x ∂μ) = ∫ x, f x
  rw [integral_tsum termMeas finiteBudget, cellSum.tsum_eq]

/-- Every whole number of periods contributes that number times the
whole-line integral, at any starting offset. Also valid for oriented
integrals over a negative number of periods. -/
theorem integral_integerPeriodization_periods {f : ℝ → ℝ}
    (integrable : Integrable f) (nonnegative : ∀ x, 0 ≤ f x) (t : ℝ) (k : ℤ) :
    (∫ x in t..t + k • (1 : ℝ), integerPeriodization f x) = k • ∫ x, f x := by
  obtain ⟨oneCellIntegrable, oneCell⟩ := integral_integerPeriodization_one_cell integrable nonnegative
  let periodic := integerPeriodization_periodic f
  rw [periodic.intervalIntegral_add_zsmul_eq k t
      (periodic.intervalIntegrable₀ one_ne_zero oneCellIntegrable),
    periodic.intervalIntegral_add_eq t 0, zero_add, oneCell]

/-- Every translated one-dimensional Gaussian series actually converges.
Past a finite threshold the squared argument exceeds the index, so the
tails are bounded by geometric series on both sides. -/
theorem summable_gaussian_translates {a : ℝ} (pos : 0 < a) (x : ℝ) :
    Summable fun n : ℤ => Real.exp (-a * (x + (n : ℝ)) ^ 2) := by
  have positiveTail (y : ℝ) : Summable fun n : ℕ => Real.exp (-a * (y + (n : ℝ)) ^ 2) := by
    obtain ⟨N, above⟩ := exists_nat_ge (2 * |y| + 4)
    apply (summable_nat_add_iff N).mp
    refine Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr pos) fun n => ?_
    let t : ℝ := (n + N : ℕ)
    have ht : 2 * |y| + 4 ≤ t := above.trans (by
      change (N : ℝ) ≤ ((n + N : ℕ) : ℝ)
      exact_mod_cast Nat.le_add_left N n)
    have halfNonnegative : 0 ≤ t / 2 := by linarith [abs_nonneg y]
    have halfBelow : t / 2 ≤ y + t := by linarith [neg_abs_le y]
    have fourBelow : 4 ≤ t := by linarith [abs_nonneg y]
    have indexBelowT : (n : ℝ) ≤ t := by
      change (n : ℝ) ≤ ((n + N : ℕ) : ℝ)
      exact_mod_cast Nat.le_add_right n N
    have tBelowSquare : t ≤ (t / 2) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr fourBelow) (show 0 ≤ t by linarith)]
    have squareBelow : (t / 2) ^ 2 ≤ (y + t) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr halfBelow)
        (show 0 ≤ y + t + t / 2 by linarith)]
    exact indexBelowT.trans (tBelowSquare.trans squareBelow)
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · simpa only [Int.cast_natCast] using positiveTail x
  · convert positiveTail (-x) using 1
    ext n
    push_cast
    congr 1
    rw [← neg_sq (x + -(n : ℝ))]
    ring

/-- A unit parameter range that covers exactly k periods has average equal
to the whole-line integral; the k periods and the change of variables
factor cancel. -/
theorem integral_integerPeriodization_windings {f : ℝ → ℝ}
    (integrable : Integrable f) (nonnegative : ∀ x, 0 ≤ f x)
    (t : ℝ) {k : ℕ} (nonzero : k ≠ 0) :
    (∫ τ in (-(1 / 2) : ℝ)..(1 / 2 : ℝ),
      integerPeriodization f (t - (k : ℝ) * τ)) = ∫ x, f x := by
  have castNonzero : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr nonzero
  rw [integral_comp_sub_mul (integerPeriodization f) castNonzero]
  have span : t - (k : ℝ) * (-(1 / 2 : ℝ)) =
      (t - (k : ℝ) * (1 / 2 : ℝ)) + (k : ℤ) • (1 : ℝ) := by
    rw [zsmul_eq_mul, Int.cast_natCast, mul_one]
    ring
  rw [span, integral_integerPeriodization_periods integrable nonnegative,
    zsmul_eq_mul, Int.cast_natCast, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ castNonzero, one_mul]

/-- The longitudinal contribution in (9). With spacing `length / k`,
integrating all the windings across `[-1/2,1/2]` contributes
`width * k / length` for every longitudinal offset. -/
theorem integral_longitudinal_fibre {width length : ℝ} (widthPos : 0 < width)
    (lengthPos : 0 < length) {k : ℕ} (kPos : 0 < k) (offset : ℝ) :
    (∫ τ in (-(1 / 2) : ℝ)..(1 / 2 : ℝ),
      ∑' m : ℤ, Real.exp (-(Real.pi / width ^ 2) *
        (offset + ((m : ℝ) * (length / (k : ℝ))) - τ * length) ^ 2)) =
      width * (k : ℝ) / length := by
  let spacing := length / (k : ℝ)
  have kRealPos : 0 < (k : ℝ) := Nat.cast_pos.mpr kPos
  have spacingPos : 0 < spacing := div_pos lengthPos kRealPos
  let a := (Real.pi / width ^ 2) * spacing ^ 2
  have aPos : 0 < a := mul_pos
    (div_pos Real.pi_pos (pow_pos widthPos 2)) (pow_pos spacingPos 2)
  let f (z : ℝ) := Real.exp (-a * z ^ 2)
  have termIdentity (τ : ℝ) (m : ℤ) :
      Real.exp (-(Real.pi / width ^ 2) *
        (offset + ((m : ℝ) * spacing) - τ * length) ^ 2) =
      f (offset / spacing - (k : ℝ) * τ + (m : ℝ)) := by
    have scaleIdentity : (k : ℝ) * spacing = length := by
      dsimp [spacing]
      field_simp
    have expand : offset + (m : ℝ) * spacing - τ * length =
        spacing * (offset / spacing - (k : ℝ) * τ + (m : ℝ)) := by
      rw [← scaleIdentity]
      field_simp
      ring
    rw [expand]
    dsimp only [f, a]
    ring_nf
  change (∫ τ in (-(1 / 2) : ℝ)..(1 / 2 : ℝ),
    ∑' m : ℤ, Real.exp (-(Real.pi / width ^ 2) *
      (offset + ((m : ℝ) * spacing) - τ * length) ^ 2)) = _
  simp_rw [termIdentity]
  change (∫ τ in (-(1 / 2) : ℝ)..(1 / 2 : ℝ),
    integerPeriodization f (offset / spacing - (k : ℝ) * τ)) = _
  rw [integral_integerPeriodization_windings (f := f) (integrable_exp_neg_mul_sq aPos)
    (fun _ => (Real.exp_pos _).le) (offset / spacing) kPos.ne']
  change (∫ x, Real.exp (-a * x ^ 2)) = _
  rw [integral_gaussian]
  have quotient : Real.pi / a = (width / spacing) ^ 2 := by
    dsimp [a]
    field_simp
  rw [quotient, Real.sqrt_sq (div_nonneg widthPos.le spacingPos.le)]
  dsimp [spacing]
  field_simp

end KiwiLean.R189.GaussianWindings
