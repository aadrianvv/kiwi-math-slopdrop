module

public import KiwiLean.R189.GaussianMoment
public import KiwiLean.R189.WindingExpectation

@[expose] public section

/-!
# R189: the inverse-norm normalizer (8)

Instead of invoking Jensen for a countable probability measure, use
its supporting-line inequality explicitly. For a positive length r
and a positive comparison radius a, the nonnegative product
(r-a)²(r+2a) gives 3a² ≤ r² + 2a³/r.

Sum with the actual Gaussian weights on nonzero lattice points.
Their mass is Z-1 and their second moment is at most g²Z by (2).
Taking a=g/√(1-1/Z) makes a²(Z-1)=g²Z and gives (8).
The final corollary substitutes this bound into the exact (10).
-/

namespace KiwiLean.R189.WindingNormalizer

open Module MeasureTheory
open KiwiLean.R189.GaussianMoment KiwiLean.R189.LatticeGaussianPoisson KiwiLean.R189.LatticeWindings
open KiwiLean.R189.WindingMassComparison KiwiLean.R189.WindingExpectation

noncomputable section

/-- The supporting-line inequality for reciprocal length as a
function of squared length. The remainder is (r-a)²(r+2a). -/
theorem inverse_length_tangent {r a : ℝ} (rPositive : 0 < r) (aPositive : 0 < a) :
    3 * a ^ 2 ≤ r ^ 2 + 2 * a ^ 3 / r := by
  have remainder : 0 ≤ (r - a) ^ 2 * (r + 2 * a) :=
    mul_nonneg (sq_nonneg _) (add_nonneg rPositive.le (mul_nonneg zero_le_two aPositive.le))
  apply (mul_le_mul_iff_left₀ rPositive).mp
  rw [add_mul, div_mul_cancel₀ _ rPositive.ne']
  nlinarith only [remainder]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The mass of the ordinary Gaussian on nonzero lattice points is Z-1,
since the omitted term is exactly one. -/
theorem nonzero_widthWeight_sum (L : Submodule ℤ E) [DiscreteTopology L]
    {B : ℝ} (BPositive : 0 < B) :
    (∑' v : NonzeroPoint L, widthWeight B v.1) = theta L B 0 - 1 := by
  classical
  have split := (widthWeight_summable L BPositive).sum_add_tsum_subtype_compl ({(0 : L)} : Finset L)
  let dropZero : {v : L // v ∉ ({(0 : L)} : Finset L)} ≃ NonzeroPoint L :=
    Equiv.subtypeEquivRight (fun v => by simp)
  have reindex : (∑' v : {v : L // v ∉ ({(0 : L)} : Finset L)}, widthWeight B v.1) =
      ∑' v : NonzeroPoint L, widthWeight B v.1 :=
    dropZero.tsum_eq (fun v : NonzeroPoint L => widthWeight B v.1)
  have split' : widthWeight B (0 : L) + (∑' v : NonzeroPoint L, widthWeight B v.1) =
      ∑' v : L, widthWeight B v := by
    rw [← reindex]
    simpa only [Finset.sum_singleton] using split
  have zeroTerm : widthWeight B (0 : L) = 1 := by simp [widthWeight]
  have fullMass : (∑' v : L, widthWeight B v) = theta L B 0 := by
    simp only [widthWeight, theta, shiftedGaussianMass, sub_zero]
  rw [zeroTerm, fullMass] at split'
  linarith only [split']

/-- Restrict the genuine Eq. (2) moment bound to the nonzero sample space. -/
theorem nonzero_second_moment (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {B : ℝ} (BPositive : 0 < B) :
    (Summable fun v : NonzeroPoint L => ‖(v.1 : E)‖ ^ 2 * widthWeight B v.1) ∧
      (∑' v : NonzeroPoint L, ‖(v.1 : E)‖ ^ 2 * widthWeight B v.1) ≤
        ((Module.finrank ℝ E : ℝ) * B ^ 2 / (2 * Real.pi)) * theta L B 0 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have full : (Summable fun v : L => ‖(v : E)‖ ^ 2 * widthWeight B v) ∧
      (∑' v : L, ‖(v : E)‖ ^ 2 * widthWeight B v) ≤
        ((Module.finrank ℝ E : ℝ) * B ^ 2 / (2 * Real.pi)) * theta L B 0 := by
    simpa only [widthWeight, gaussianWeight] using gaussian_second_moment_bound L BPositive
  refine ⟨full.1.comp_injective Subtype.val_injective, ?_⟩
  exact (full.1.tsum_subtype_le _ {v : L | v ≠ 0}
    (fun _ => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))).trans full.2

/-- The supporting line summed with the actual nonzero Gaussian weights.
All three involved series are summable before applying monotonicity. -/
theorem summed_inverse_length_tangent (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {B a : ℝ}
    (BPositive : 0 < B) (aPositive : 0 < a) :
    3 * a ^ 2 * (theta L B 0 - 1) ≤
      (∑' v : NonzeroPoint L, ‖(v.1 : E)‖ ^ 2 * widthWeight B v.1) +
        2 * a ^ 3 * sampleNormalizer L B := by
  have widthSum : Summable fun v : NonzeroPoint L => widthWeight B v.1 :=
    (widthWeight_summable L BPositive).comp_injective Subtype.val_injective
  have momentSum := (nonzero_second_moment L BPositive).1
  have sampleSum := sampleWeight_summable L BPositive
  have compare (v : NonzeroPoint L) :
      (3 * a ^ 2) * widthWeight B v.1 ≤
        (‖(v.1 : E)‖ ^ 2 * widthWeight B v.1 + (2 * a ^ 3) * sampleWeight B v) := by
    let r := ‖(v.1 : E)‖
    let w := widthWeight B v.1
    have rPositive : 0 < r := norm_pos_iff.mpr (fun h => v.property (Subtype.ext h))
    calc
      _ ≤ (r ^ 2 + 2 * a ^ 3 / r) * w :=
        mul_le_mul_of_nonneg_right (inverse_length_tangent rPositive aPositive) (Real.exp_nonneg _)
      _ = _ := by
        change _ = r ^ 2 * w + (2 * a ^ 3) * (w / r)
        ring
  calc
    _ = ∑' v : NonzeroPoint L, (3 * a ^ 2) * widthWeight B v.1 := by
      rw [tsum_mul_left, nonzero_widthWeight_sum L BPositive]
    _ ≤ tsum (fun v : NonzeroPoint L =>
        ‖(v.1 : E)‖ ^ 2 * widthWeight B v.1 + (2 * a ^ 3) * sampleWeight B v) :=
      (widthSum.mul_left _).tsum_le_tsum compare (momentSum.add (sampleSum.mul_left _))
    _ = _ := by rw [momentSum.tsum_add (sampleSum.mul_left _), tsum_mul_left, sampleNormalizer]

/-- Equation (8), for W from the inverse-norm sampling law and
g = B√(h/(2π)). The only moment input is the actual proved (2). -/
theorem sampleNormalizer_lower_bound_eq_eight (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L]
    {B : ℝ} (BPositive : 0 < B) :
    let Z := theta L B 0
    let g := B * Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * Real.pi))
    Z / g * (1 - 1 / Z) ^ ((3 : ℝ) / 2) ≤ sampleNormalizer L B := by
  intro Z g
  let : Nontrivial E := Function.Injective.nontrivial (f := (fun v : L => (v : E)))
    Subtype.val_injective
  have rankPositive : 0 < (Module.finrank ℝ E : ℝ) :=
    Nat.cast_pos.mpr (Module.finrank_pos_iff.mpr inferInstance)
  have scalePositive : 0 < (Module.finrank ℝ E : ℝ) / (2 * Real.pi) :=
    div_pos rankPositive Real.two_pi_pos
  have gPositive : 0 < g := mul_pos BPositive (Real.sqrt_pos.2 scalePositive)
  have ZGreaterOne : 1 < Z := one_lt_theta_of_nontrivial L BPositive
  have ZPositive : 0 < Z := zero_lt_one.trans ZGreaterOne
  let q := 1 - 1 / Z
  have qPositive : 0 < q :=
    sub_pos.mpr ((div_lt_iff₀ ZPositive).mpr (by simpa using ZGreaterOne))
  have qTimesZ : q * Z = Z - 1 := by
    change (1 - 1 / Z) * Z = _
    rw [sub_mul, one_mul, div_mul_cancel₀ _ ZPositive.ne']
  let a := g / Real.sqrt q
  have aPositive : 0 < a := div_pos gPositive (Real.sqrt_pos.2 qPositive)
  have gSquared : g ^ 2 = (Module.finrank ℝ E : ℝ) * B ^ 2 / (2 * Real.pi) := by
    change (B * Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * Real.pi))) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt scalePositive.le]
    ring
  have momentBudget : a ^ 2 * (Z - 1) =
      ((Module.finrank ℝ E : ℝ) * B ^ 2 / (2 * Real.pi)) * Z := by
    calc
      _ = g ^ 2 / q * (q * Z) := by
        rw [qTimesZ]
        change (g / Real.sqrt q) ^ 2 * (Z - 1) = _
        rw [div_pow, Real.sq_sqrt qPositive.le]
      _ = (g ^ 2 / q * q) * Z := by ring
      _ = _ := by rw [div_mul_cancel₀ _ qPositive.ne', gSquared]
  have boundAtTangent : 3 * a ^ 2 * (Z - 1) ≤
      a ^ 2 * (Z - 1) + 2 * a ^ 3 * sampleNormalizer L B :=
    (summed_inverse_length_tangent L BPositive aPositive).trans
      (add_le_add ((nonzero_second_moment L BPositive).2.trans_eq momentBudget.symm) le_rfl)
  have tiltBound : Z - 1 ≤ a * sampleNormalizer L B := by
    apply (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (pow_pos aPositive 2))).mp
    nlinarith only [boundAtTangent]
  have normalizedBound : (Z - 1) / a ≤ sampleNormalizer L B :=
    (div_le_iff₀ aPositive).mpr (tiltBound.trans_eq (mul_comm _ _))
  have exactPower : q ^ ((3 : ℝ) / 2) = q * Real.sqrt q := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add qPositive,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  change Z / g * q ^ ((3 : ℝ) / 2) ≤ _
  calc
    _ = (q * Z) * Real.sqrt q / g := by rw [exactPower]; ring
    _ = (Z - 1) / a := by
      rw [qTimesZ]
      change _ = (Z - 1) / (g / Real.sqrt q)
      rw [div_div_eq_mul_div]
    _ ≤ _ := normalizedBound

/-- No sampling-bound input remains in (10)'s exact finite comparison.
The correction is kept as a real power rather than replaced by Big-O. -/
theorem winding_expectation_bound_eq_ten (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L]
    {B s : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) :
    let Z := theta L B 0
    let radius := Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * Real.pi))
    windingExpectation L B s ≤ (radius * (B / s) / (1 - 1 / Z) ^ ((3 : ℝ) / 2)) *
      (∫ τ in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), windingJointMass L B s τ / Z) :=
  winding_expectation_eq_ten_from_eight L BPositive sPositive
    (sampleNormalizer_lower_bound_eq_eight L BPositive)

end
end KiwiLean.R189.WindingNormalizer
