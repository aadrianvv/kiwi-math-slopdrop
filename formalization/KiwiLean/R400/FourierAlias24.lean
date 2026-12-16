module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R400: soundness of the Fourier alias margin

The first result transfers an exact convergent Fourier expansion on the
24 shift-indexed samples to an infinite sum over one congruence class.
The later estimate assumes the exponential coefficient bound (9) in the
manuscript; it does not prove that bound or evaluate the interval samples.
-/

namespace KiwiLean.R400
noncomputable section

open Finset

/-- The character at a shifted integer sample index. -/
def samplePhase (root : ℂ) (shift : ℤ) (j : ℕ) (mode : ℤ) : ℂ :=
  root ^ (((j : ℤ) + shift) * mode)

/-- Divide the sum of demodulated samples by 24, as in the Python checker. -/
def discreteCoefficient24 (root : ℂ) (shift : ℤ) (sample : ℕ → ℂ) (mode : ℤ) : ℂ :=
  (∑ j ∈ range 24, sample j * samplePhase root shift j (-mode)) / 24

private theorem samplePhase_mul (root : ℂ) (nonzero : root ≠ 0) (shift : ℤ) (j : ℕ)
    (mode freq : ℤ) :
    samplePhase root shift j mode * samplePhase root shift j freq =
      samplePhase root shift j (mode + freq) := by
  unfold samplePhase
  rw [← zpow_add₀ nonzero]
  congr 1
  ring

/-- Shifted character orthogonality. When the character is trivial the shift
has no effect; otherwise the ordinary geometric sum vanishes. -/
theorem sum_samplePhase24 {root : ℂ} (primitive : IsPrimitiveRoot root 24)
    (shift mode : ℤ) :
    (∑ j ∈ range 24, samplePhase root shift j mode) =
      if (24 : ℤ) ∣ mode then 24 else 0 := by
  have nonzero := primitive.ne_zero (by decide)
  let step := root ^ mode
  have step24 : step ^ (24 : ℕ) = 1 := by
    change (root ^ mode) ^ (24 : ℕ) = 1
    rw [← zpow_natCast, ← zpow_mul]
    exact (primitive.zpow_eq_one_iff_dvd _).2 ⟨mode, mul_comm _ _⟩
  have separatePhase (j : ℕ) : samplePhase root shift j mode =
      root ^ (shift * mode) * step ^ j := by
    unfold samplePhase step
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ nonzero]
    congr 1
    ring
  simp_rw [separatePhase]
  rw [← Finset.mul_sum]
  split_ifs with divides
  · have stepOne : step = 1 := (primitive.zpow_eq_one_iff_dvd _).2 divides
    have shiftOne : root ^ (shift * mode) = 1 := by
      apply (primitive.zpow_eq_one_iff_dvd _).2
      obtain ⟨j, rfl⟩ := divides
      exact ⟨shift * j, by ring⟩
    simp [stepOne, shiftOne]
  · have stepNotOne : step ≠ 1 := fun equal => divides ((primitive.zpow_eq_one_iff_dvd _).1 equal)
    have productZero := geom_sum_mul step 24
    rw [step24, sub_self] at productZero
    have sumZero := (mul_eq_zero.mp productZero).resolve_right (sub_ne_zero.mpr stepNotOne)
    rw [sumZero, mul_zero]

/-- Every sample is the value of the exact Fourier series at its stated
character. The resulting average is exactly the sum of the aliased modes. -/
theorem hasSum_discreteAliases24 {root : ℂ} (primitive : IsPrimitiveRoot root 24)
    (shift : ℤ) (sample : ℕ → ℂ) (coefficient : ℤ → ℂ)
    (representation : ∀ j ∈ range 24,
      HasSum (fun mode : ℤ => coefficient mode * samplePhase root shift j mode) (sample j))
    (mode : ℤ) :
    HasSum (fun k : ℤ => coefficient (mode + 24 * k)) (discreteCoefficient24 root shift sample mode) := by
  have nonzero := primitive.ne_zero (by decide)
  let weighted := fun j k => coefficient k * samplePhase root shift j k *
    samplePhase root shift j (-mode)
  have raw :
      HasSum (fun k : ℤ => ∑ j ∈ range 24, weighted j k)
        (∑ j ∈ range 24, sample j * samplePhase root shift j (-mode)) :=
    hasSum_sum fun j hj => (representation j hj).mul_right _
  have perMode (k : ℤ) :
      (∑ j ∈ range 24, weighted j k) / 24 =
        if (24 : ℤ) ∣ k - mode then coefficient k else 0 := by
    have combine (j : ℕ) : weighted j k = coefficient k * samplePhase root shift j (k - mode) := by
      dsimp [weighted]
      rw [mul_assoc, samplePhase_mul root nonzero, sub_eq_add_neg]
    simp_rw [combine]
    rw [← Finset.mul_sum, sum_samplePhase24 primitive]
    split_ifs <;> norm_num
  have supported :
      HasSum (fun k : ℤ => if (24 : ℤ) ∣ k - mode then coefficient k else 0)
        (discreteCoefficient24 root shift sample mode) :=
    (raw.div_const 24).congr_fun (fun k => (perMode k).symm)
  let lift := fun j : ℤ => mode + 24 * j
  have injective : Function.Injective lift := by
    intro x y heq
    dsimp [lift] at heq
    omega
  have misses (k : ℤ) (missing : k ∉ Set.range lift) : ¬ (24 : ℤ) ∣ k - mode := by
    rintro ⟨j, eq⟩
    exact missing ⟨j, by dsimp [lift]; omega⟩
  have alongLift := (injective.hasSum_iff (fun k missing =>
    by simp [misses k missing])).mpr supported
  refine alongLift.congr_fun fun k => ?_
  have divides : (24 : ℤ) ∣ lift k - mode := ⟨k, by dsimp [lift]; ring⟩
  simp only [Function.comp_apply, divides, ite_true, lift]

/-- The actual sample angles use index j - 12 for j = 0, ..., 23. -/
def fourierSampleAngle24 (j : ℕ) : ℝ := 2 * Real.pi * ((j : ℝ) - 12) / 24

def fourierRoot24 : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 24)

theorem fourierRoot24_primitive : IsPrimitiveRoot fourierRoot24 24 :=
  Complex.isPrimitiveRoot_exp 24 (by decide)

/-- Identify the primitive-root character with the manuscript's real angle. -/
theorem fourierSamplePhase24_eq_exp (j : ℕ) (mode : ℤ) :
    samplePhase fourierRoot24 (-12) j mode =
      Complex.exp ((fourierSampleAngle24 j : ℂ) * Complex.I * (mode : ℂ)) := by
  unfold samplePhase fourierRoot24 fourierSampleAngle24
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- The coefficient decay from (9), assumed rather than proved here. -/
def StripCoefficientBounds (coefficient : ℤ → ℂ) : Prop :=
  ∀ k, ‖coefficient k‖ ≤ (3000 : ℝ) / 6 ^ k.natAbs

/-- Ratio of successive geometric bounds along one alias class. -/
def aliasRatio24 : ℝ := ((6 : ℝ) ^ 24)⁻¹

/-- Exact error used by the integer checker for each retained mode. -/
def aliasError24 (mode : ℤ) : ℝ := 6001 / (6 : ℝ) ^ (24 - mode.natAbs)

private theorem aliasRatio24_nonneg : 0 ≤ aliasRatio24 := by
  norm_num [aliasRatio24]

private theorem aliasRatio24_lt_one : aliasRatio24 < 1 := by
  norm_num [aliasRatio24]

private theorem coefficientAlongAlias_le (coefficient : ℤ → ℂ)
    (strip : StripCoefficientBounds coefficient) (mode k : ℤ) :
    ‖coefficient (mode + 24 * k)‖ ≤ ((3000 : ℝ) * 6 ^ mode.natAbs) * aliasRatio24 ^ k.natAbs := by
  have distance : 24 * k.natAbs ≤ (mode + 24 * k).natAbs + mode.natAbs := by
    calc
      _ = (24 * k).natAbs := by simp [Int.natAbs_mul]
      _ = ((mode + 24 * k) + -mode).natAbs := by congr 1; ring
      _ ≤ _ := by simpa only [Int.natAbs_neg] using Int.natAbs_add_le (mode + 24 * k) (-mode)
  have denominator :
      (6 : ℝ) ^ (24 * k.natAbs) ≤ 6 ^ ((mode + 24 * k).natAbs + mode.natAbs) :=
    pow_le_pow_right₀ (by norm_num) distance
  calc
    ‖coefficient (mode + 24 * k)‖ ≤ (3000 : ℝ) / 6 ^ (mode + 24 * k).natAbs := strip _
    _ = ((3000 : ℝ) * 6 ^ mode.natAbs) / 6 ^ ((mode + 24 * k).natAbs + mode.natAbs) := by
      rw [pow_add]
      field_simp
    _ ≤ ((3000 : ℝ) * 6 ^ mode.natAbs) / 6 ^ (24 * k.natAbs) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) denominator
    _ = _ := by rw [aliasRatio24, pow_mul, div_eq_mul_inv, inv_pow]

/-- Comparison with a one-sided geometric series starting at its first
positive exponent. -/
private theorem geometricTail {f : ℕ → ℂ} {scale ratio : ℝ}
    (ratioNonneg : 0 ≤ ratio) (ratioSmall : ratio < 1)
    (pointwise : ∀ j, ‖f j‖ ≤ scale * ratio ^ (j + 1)) :
    Summable f ∧ ‖(∑' j, f j)‖ ≤ scale * ratio / (1 - ratio) := by
  have majorant : Summable fun j : ℕ => (scale * ratio) * ratio ^ j :=
    (summable_geometric_of_lt_one ratioNonneg ratioSmall).mul_left _
  have bound (j : ℕ) : ‖f j‖ ≤ (scale * ratio) * ratio ^ j := by
    simpa only [pow_succ', mul_assoc] using pointwise j
  have norms : Summable fun j => ‖f j‖ :=
    majorant.of_nonneg_of_le (fun j => norm_nonneg (f j)) bound
  refine ⟨norms.of_norm, (norm_tsum_le_tsum_norm norms).trans ?_⟩
  calc
    (∑' j, ‖f j‖) ≤ ∑' j : ℕ, (scale * ratio) * ratio ^ j :=
      Summable.tsum_le_tsum bound norms majorant
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one ratioNonneg ratioSmall, div_eq_mul_inv]

/-- Bound the aliases away from k = 0 by two positive-exponent geometric
tails. This step uses only the given strip bound and the alias HasSum. -/
theorem aliasError_of_hasSum24 (coefficient : ℤ → ℂ) (strip : StripCoefficientBounds coefficient)
    (mode : ℤ) (inBand : mode.natAbs ≤ 10) {average : ℂ}
    (aliasSum : HasSum (fun k : ℤ => coefficient (mode + 24 * k)) average) :
    ‖average - coefficient mode‖ ≤ aliasError24 mode := by
  let scale : ℝ := 3000 * 6 ^ mode.natAbs
  let f := fun k : ℤ => coefficient (mode + 24 * k)
  let rightTail := fun j : ℕ => f ((j : ℤ) + 1)
  let leftTail := fun j : ℕ => f (-((j : ℤ) + 1))
  have rightPoint (j : ℕ) : ‖rightTail j‖ ≤ scale * aliasRatio24 ^ (j + 1) := by
    simpa only [rightTail, f, scale, ← Nat.cast_succ, Int.natAbs_natCast] using
      coefficientAlongAlias_le coefficient strip mode ((j : ℤ) + 1)
  have leftPoint (j : ℕ) : ‖leftTail j‖ ≤ scale * aliasRatio24 ^ (j + 1) := by
    simpa only [leftTail, f, scale, Int.natAbs_neg, ← Nat.cast_succ, Int.natAbs_natCast] using
      coefficientAlongAlias_le coefficient strip mode (-((j : ℤ) + 1))
  obtain ⟨_, rightBound⟩ :=
    geometricTail aliasRatio24_nonneg aliasRatio24_lt_one rightPoint
  obtain ⟨leftSummable, leftBound⟩ :=
    geometricTail aliasRatio24_nonneg aliasRatio24_lt_one leftPoint
  have sumNonnegativeIndex : Summable fun j : ℕ => f (j : ℤ) :=
    aliasSum.summable.comp_injective Nat.cast_injective
  have split : (∑' k : ℤ, f k) = coefficient mode + (∑' j, rightTail j) + ∑' j, leftTail j := by
    rw [tsum_of_nat_of_neg_add_one sumNonnegativeIndex leftSummable,
      sumNonnegativeIndex.tsum_eq_zero_add]
    simp only [rightTail, leftTail, f, Nat.cast_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
  have difference : average - coefficient mode = (∑' j, rightTail j) + ∑' j, leftTail j := by
    rw [← aliasSum.tsum_eq, show (∑' k : ℤ, coefficient (mode + 24 * k)) = ∑' k : ℤ, f k from rfl, split]
    ring
  have exponentSplit : 24 - mode.natAbs + mode.natAbs = 24 := by omega
  have powerSplit : (6 : ℝ) ^ 24 = 6 ^ (24 - mode.natAbs) * 6 ^ mode.natAbs := by
    rw [← pow_add, exponentSplit]
  have scaledRatio : scale * aliasRatio24 = (3000 : ℝ) / 6 ^ (24 - mode.natAbs) := by
    dsimp [scale, aliasRatio24]
    rw [powerSplit]
    field_simp
  have numerator : (6000 : ℝ) / (1 - aliasRatio24) ≤ 6001 := by
    norm_num [aliasRatio24]
  calc
    ‖average - coefficient mode‖ ≤ ‖∑' j, rightTail j‖ + ‖∑' j, leftTail j‖ := by
      rw [difference]
      exact norm_add_le _ _
    _ ≤ scale * aliasRatio24 / (1 - aliasRatio24) +
          scale * aliasRatio24 / (1 - aliasRatio24) := add_le_add rightBound leftBound
    _ = ((6000 : ℝ) / (1 - aliasRatio24)) / 6 ^ (24 - mode.natAbs) := by
      rw [scaledRatio]
      ring
    _ ≤ aliasError24 mode := div_le_div_of_nonneg_right numerator (by positivity)

/-- Convergent Fourier expansions at the actual 24 angles used in the replay. -/
def FourierSamples24 (sample : ℕ → ℂ) (coefficient : ℤ → ℂ) : Prop :=
  ∀ j ∈ range 24, HasSum
    (fun k : ℤ => coefficient k *
      Complex.exp ((fourierSampleAngle24 j : ℂ) * Complex.I * (k : ℂ))) (sample j)

/-- The exact discrete average at the 24 angles from -π through 11π/12. -/
def fourierAverage24 (sample : ℕ → ℂ) (mode : ℤ) : ℂ :=
  discreteCoefficient24 fourierRoot24 (-12) sample mode

/-- Conditional Fourier-to-finite interface for step 2 of §5. -/
theorem aliasErrorBound24 (sample : ℕ → ℂ) (coefficient : ℤ → ℂ)
    (series : FourierSamples24 sample coefficient) (strip : StripCoefficientBounds coefficient)
    (mode : ℤ) (inBand : mode.natAbs ≤ 10) :
    ‖fourierAverage24 sample mode - coefficient mode‖ ≤ aliasError24 mode := by
  apply aliasError_of_hasSum24 coefficient strip mode inBand
  apply hasSum_discreteAliases24 fourierRoot24_primitive
  intro j hj
  simpa only [fourierSamplePhase24_eq_exp] using series j hj

/-- An externally established upper bound on the magnitude of the discrete
average, plus the alias allowance, controls the true coefficient. A shift
of the coefficient is allowed, as in the winding check at mode zero. -/
theorem fourierCoefficientCap24 (sample : ℕ → ℂ) (coefficient : ℤ → ℂ)
    (series : FourierSamples24 sample coefficient) (strip : StripCoefficientBounds coefficient)
    (mode : ℤ) (inBand : mode.natAbs ≤ 10) (offset : ℂ) (cap limit : ℝ)
    (sampleCap : ‖fourierAverage24 sample mode + offset‖ ≤ cap)
    (passes : cap + aliasError24 mode < limit) :
    ‖coefficient mode + offset‖ < limit := by
  have difference :
      coefficient mode + offset =
        (fourierAverage24 sample mode + offset) - (fourierAverage24 sample mode - coefficient mode) := by
    ring
  rw [difference]
  exact ((norm_sub_le _ _).trans (add_le_add sampleCap
    (aliasErrorBound24 sample coefficient series strip mode inBand))).trans_lt passes

/-- Sound handoff from an enclosing rectangle to the exact magnitude
majorant used by the integer checker. No rectangle is constructed here. -/
theorem norm_le_rectangleMass {z : ℂ} {realLow realHigh imagLow imagHigh : ℝ}
    (realLower : realLow ≤ z.re) (realUpper : z.re ≤ realHigh)
    (imagLower : imagLow ≤ z.im) (imagUpper : z.im ≤ imagHigh) :
    ‖z‖ ≤ max (-realLow) realHigh + max (-imagLow) imagHigh := by
  have realAbs : |z.re| ≤ max (-realLow) realHigh := by
    refine abs_le.mpr ⟨?_, realUpper.trans (le_max_right _ _)⟩
    linarith [le_max_left (-realLow) realHigh]
  have imagAbs : |z.im| ≤ max (-imagLow) imagHigh := by
    refine abs_le.mpr ⟨?_, imagUpper.trans (le_max_right _ _)⟩
    linarith [le_max_left (-imagLow) imagHigh]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add realAbs imagAbs)

/-- At zero, a cap below 1/10 after alias correction determines the integer
winding, provided integrality of the zero coefficient is already known. -/
theorem winding_eq_of_zeroMode24 (sample : ℕ → ℂ) (coefficient : ℤ → ℂ)
    (series : FourierSamples24 sample coefficient) (strip : StripCoefficientBounds coefficient)
    (winding t : ℤ) (integerMode : coefficient 0 = (winding : ℂ))
    (cap : ℝ) (sampleCap : ‖fourierAverage24 sample 0 + (t : ℂ)‖ ≤ cap)
    (passes : cap + aliasError24 0 < 1 / 10) :
    winding = -t := by
  have close : ‖((winding + t : ℤ) : ℂ)‖ < 1 / 10 := by
    simpa only [integerMode, Int.cast_add] using
      fourierCoefficientCap24 sample coefficient series strip 0 (by decide)
        (t : ℂ) cap (1 / 10) sampleCap passes
  have absCast : |((winding + t : ℤ) : ℝ)| = ((winding + t).natAbs : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_natCast] using
      congrArg (fun m : ℤ => (m : ℝ)) (Int.abs_eq_natAbs (winding + t))
  rw [Complex.norm_intCast, absCast] at close
  have lessThanOne : (winding + t).natAbs < 1 := by
    exact_mod_cast close.trans (by norm_num : (1 / 10 : ℝ) < 1)
  have zero : winding + t = 0 := by
    apply Int.natAbs_eq_zero.mp
    omega
  omega

/-- At a nonzero mode, transfer the checker's millionth cap to the logarithm
coefficient, given its analytic relation to the logarithmic derivative. -/
theorem logarithmCoefficientCap24 (sample : ℕ → ℂ) (coefficient : ℤ → ℂ)
    (series : FourierSamples24 sample coefficient) (strip : StripCoefficientBounds coefficient)
    (mode : ℤ) (inBand : mode.natAbs ≤ 10) (nonzeroMode : mode ≠ 0)
    (logCoefficient : ℂ) (logRelation : ‖logCoefficient‖ = ‖coefficient mode‖ / mode.natAbs)
    (cap : ℝ) (millionths : ℕ) (sampleCap : ‖fourierAverage24 sample mode‖ ≤ cap)
    (passes : cap + aliasError24 mode < (mode.natAbs : ℝ) * millionths / 10 ^ 6) :
    ‖logCoefficient‖ < (millionths : ℝ) / 10 ^ 6 := by
  have positive : 0 < (mode.natAbs : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun eq => nonzeroMode (Int.natAbs_eq_zero.mp eq))
  have beforeDivision := fourierCoefficientCap24 sample coefficient series strip mode inBand
    0 cap ((mode.natAbs : ℝ) * millionths / 10 ^ 6) (by simpa only [add_zero] using sampleCap) passes
  rw [logRelation]
  apply (div_lt_iff₀ positive).mpr
  calc
    ‖coefficient mode‖ < (mode.natAbs : ℝ) * millionths / 10 ^ 6 := by
      simpa only [add_zero] using beforeDivision
    _ = _ := by ring

end
end KiwiLean.R400
