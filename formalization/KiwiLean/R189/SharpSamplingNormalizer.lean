import KiwiLean.R189.WindingCentralErrors
import KiwiLean.R189.WindingContractionArithmetic

/-!
# R189 small peels: actual sampling normalizer at the sharp scale

The lower bound Bσ≥4 suffices for the source's exponentially small
normalization error. No old Bσ≥H or old scale hypothesis is used.
The resulting literal Eq. (10) and reciprocal sampling mass will
be used independently for the winding expectation and shell tails.
-/

noncomputable section

open MeasureTheory Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.WindingExpectation KiwiLean.R189.WindingNormalizer KiwiLean.R189.WindingMassComparison
open KiwiLean.R189.WindingCentralErrors KiwiLean.R189.WindingContractionArithmetic

namespace KiwiLean.R189.SharpSamplingNormalizer

private theorem reciprocal_four_pow_budget {h : ℕ} (hLarge : 8192 ≤ h) :
    16 * (1 / (4 : ℝ) ^ h) ≤ (1 / 1000 : ℝ) / (h : ℝ) := by
  let H := (h : ℝ)
  have large : (8192 : ℝ) ≤ H := by change (8192 : ℝ) ≤ (h : ℝ); exact_mod_cast hLarge
  have hPos : 0 < H := by linarith only [large]
  have decay : (1 / (4 : ℝ) ^ h) ≤ Real.exp (-H) := by
    rw [one_div, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      ← Real.exp_neg, show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    have lower := mul_le_mul_of_nonneg_right log_two_bounds.1 hPos.le
    exact Real.exp_le_exp.mpr (by change -((Real.log 2 + Real.log 2) * H) ≤ -H; linarith only [lower])
  have budget : (16 * 720 : ℝ) ≤ (1 / 1000 : ℝ) * H ^ 5 := by
    calc
      _ ≤ (1 / 1000 : ℝ) * (8192 : ℝ) ^ 5 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) large _) (by norm_num)
  calc
    _ ≤ 16 * (720 / H ^ 6) :=
      mul_le_mul_of_nonneg_left (decay.trans (exp_neg_le_six hPos)) (by norm_num)
    _ = (16 * 720 : ℝ) / H ^ 6 := by ring
    _ ≤ ((1 / 1000 : ℝ) * H ^ 5) / H ^ 6 := div_le_div_of_nonneg_right budget (by positivity)
    _ = _ := by change _ = (1 / 1000 : ℝ) / H; field_simp [hPos.ne']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual partition function Z and the common sampling correction. -/
theorem sharp_inverse_sampling_correction_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (hLarge : 8192 ≤ Module.finrank ℝ E) {σ B : ℝ}
    (σPositive : 0 < σ) (bPositive : 0 < B) (productGe : 4 ≤ B * σ)
    (massDual : theta (integralDual L) σ 0 ≤ 2) :
    2 ≤ theta L B 0 ∧
      ((1 - 1 / theta L B 0) ^ ((3 : ℝ) / 2))⁻¹ ≤
        1 + (1 / 1000 : ℝ) / (Module.finrank ℝ E : ℝ) := by
  let Z := theta L B 0
  let h := Module.finrank ℝ E
  have massLower : (4 : ℝ) ^ h / 2 ≤ Z :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) productGe h)
      (by norm_num)).trans (theta_lower_eq_126 L bPositive σPositive massDual)
  have hOne : 1 ≤ h := (by norm_num : 1 ≤ 8192).trans hLarge
  have fourLower : (4 : ℝ) ≤ (4 : ℝ) ^ h := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hOne : (4 : ℝ) ^ 1 ≤ _)
  have zLarge : 2 ≤ Z :=
    ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith only [fourLower])).trans massLower
  refine ⟨zLarge, (inverse_sampling_correction_le zLarge).trans ?_⟩
  have eight : 8 / Z ≤ 16 * (1 / (4 : ℝ) ^ h) := by
    calc
      _ ≤ 8 / ((4 : ℝ) ^ h / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) massLower
      _ = _ := by ring
  exact add_le_add le_rfl (eight.trans (reciprocal_four_pow_budget hLarge))

/-- For any actual sharp sample, the reciprocal normalization costs at
most 2g/Z. Used for actual upper, dyadic lower and terminal tiny tails. -/
theorem sharp_reciprocal_sampleNormalizer_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L]
    (hLarge : 8192 ≤ Module.finrank ℝ E) {σ B : ℝ}
    (σPositive : 0 < σ) (bPositive : 0 < B) (productGe : 4 ≤ B * σ)
    (massDual : theta (integralDual L) σ 0 ≤ 2) :
    1 / sampleNormalizer L B ≤
      2 * (B * peelRadius (Module.finrank ℝ E : ℝ)) / theta L B 0 := by
  let H := (Module.finrank ℝ E : ℝ)
  let Z := theta L B 0
  let W := sampleNormalizer L B
  let g := B * peelRadius H
  let c := (1 - 1 / Z) ^ ((3 : ℝ) / 2)
  have hRealLarge : (8192 : ℝ) ≤ H := by
    change (8192 : ℝ) ≤ (Module.finrank ℝ E : ℝ)
    exact_mod_cast hLarge
  have hPos : 0 < H := by linarith
  have gPos : 0 < g := mul_pos bPositive (Real.sqrt_pos.mpr (div_pos hPos Real.two_pi_pos))
  have estimate := sharp_inverse_sampling_correction_le L hLarge σPositive bPositive productGe massDual
  have zPos : 0 < Z := zero_lt_two.trans_le estimate.1
  have cPos : 0 < c := Real.rpow_pos_of_pos
    (sub_pos.mpr ((div_lt_iff₀ zPos).mpr (by linarith only [estimate.1]))) _
  have lower : Z / g * c ≤ W := sampleNormalizer_lower_bound_eq_eight L bPositive
  have normUpper : c⁻¹ ≤ 2 := estimate.2.trans
    (by have := (div_le_iff₀ hPos).mpr (show (1 / 1000 : ℝ) ≤ 1 * H by linarith); linarith)
  calc
    _ ≤ 1 / (Z / g * c) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos (div_pos zPos gPos) cPos) lower
    _ = (g / Z) * c⁻¹ := by field_simp [gPos.ne', zPos.ne', cPos.ne']
    _ ≤ (g / Z) * 2 := mul_le_mul_of_nonneg_left normUpper (div_nonneg gPos.le zPos.le)
    _ = _ := by ring

/-- The actual (10) with the common sharp correction made explicit.
The central and outside contributions may now be split separately. -/
theorem sharp_winding_expectation_prefactor_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L]
    (hLarge : 8192 ≤ Module.finrank ℝ E) {σ B s : ℝ}
    (σPositive : 0 < σ) (bPositive : 0 < B) (sPositive : 0 < s) (productGe : 4 ≤ B * σ)
    (massDual : theta (integralDual L) σ 0 ≤ 2) :
    windingExpectation L B s ≤
      (1 + (1 / 1000 : ℝ) / (Module.finrank ℝ E : ℝ)) *
        ((peelRadius (Module.finrank ℝ E : ℝ) * (B / s)) *
          (∫ τ : ℝ in (-(1 / 2) : ℝ)..(1 / 2), windingJointMass L B s τ / theta L B 0)) := by
  let H := (Module.finrank ℝ E : ℝ)
  let Z := theta L B 0
  let c := (1 - 1 / Z) ^ ((3 : ℝ) / 2)
  let det := peelRadius H * (B / s)
  let I := ∫ τ : ℝ in (-(1 / 2) : ℝ)..(1 / 2), windingJointMass L B s τ / Z
  have estimate := sharp_inverse_sampling_correction_le L hLarge σPositive bPositive productGe massDual
  have zPos : 0 < Z := zero_lt_two.trans_le estimate.1
  have INonneg : 0 ≤ I :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num)
      fun _ => div_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _) zPos.le
  have detNonneg : 0 ≤ det := mul_nonneg (Real.sqrt_nonneg _) (div_nonneg bPositive.le sPositive.le)
  have source := winding_expectation_eq_ten_from_eight L bPositive sPositive
    (sampleNormalizer_lower_bound_eq_eight L bPositive)
  calc
    _ ≤ (det / c) * I := source
    _ = c⁻¹ * (det * I) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right estimate.2 (mul_nonneg detNonneg INonneg)

end KiwiLean.R189.SharpSamplingNormalizer
