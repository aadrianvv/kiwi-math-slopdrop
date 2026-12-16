module

public import KiwiLean.R189.WindingCentralReduction

@[expose] public section

/-!
# R189: the finite central correction is exponentially small

The dual mass hypothesis, Poisson, and the zero term give
Z≥(Bσ)^h/2, as in the source. The source scales force Bσ≥h.
Consequently the dual correction is at most 2·2⁻ʰ, while the
reciprocal sampling correction is at most 1+16·2⁻ʰ.
We retain a simple explicit combined factor 1+50·2⁻ʰ.

This accounts for the multiplicative error in the central
reduction (12), not for the size of the central kernel integral.
-/

namespace KiwiLean.R189.WindingCentralErrors

open MeasureTheory Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.WindingMassComparison KiwiLean.R189.WindingExpectation
open KiwiLean.R189.WindingOutsideScales KiwiLean.R189.WindingCentralReduction

noncomputable section

/-- The source's scales imply Bσ≥h. This uses σ⁴≤σ and σ≤1/h,
rather than a new arithmetic hypothesis. -/
theorem rank_le_width_product {h : ℕ} {σ B s : ℝ} (P : PeelScales h σ B s) :
    (h : ℝ) ≤ B * σ := by
  have sigmaLeOne : σ ≤ 1 := P.sigma_half.trans (by norm_num)
  have fourthLe : σ ^ 4 ≤ σ := by
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ]
    exact mul_le_of_le_one_left P.sigmaPositive.le (pow_le_one₀ P.sigmaPositive.le sigmaLeOne)
  have rankReciprocal : (h : ℝ) ≤ 1 / σ := (le_div_iff₀ P.sigmaPositive).mpr (by
    have hσ := (le_div_iff₀ P.rank_real_positive).mp P.sigmaRank
    simpa only [mul_comm] using hσ)
  calc
    _ ≤ 1 / σ := rankReciprocal
    _ ≤ 1 / σ ^ 4 := div_le_div_of_nonneg_left zero_le_one (pow_pos P.sigmaPositive _) fourthLe
    _ = (1 / σ ^ 5) * σ := by
      field_simp [P.sigmaPositive.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right P.BLower P.sigmaPositive.le

/-- Elementary bound on the reciprocal normalization factor at Z≥2. -/
theorem inverse_sampling_correction_le {Z : ℝ} (ZLarge : 2 ≤ Z) :
    ((1 - 1 / Z) ^ ((3 : ℝ) / 2))⁻¹ ≤ 1 + 8 / Z := by
  let x := 1 / Z
  let a := 1 - x
  have ZPositive : 0 < Z := zero_lt_two.trans_le ZLarge
  have xNonneg : 0 ≤ x := div_nonneg zero_le_one ZPositive.le
  have xHalf : x ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) ZLarge
  have aHalf : (1 / 2 : ℝ) ≤ a := by dsimp only [a]; linarith only [xHalf]
  have aPositive : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans_le aHalf
  have aLeOne : a ≤ 1 := sub_le_self _ xNonneg
  have powerOrder : a ^ 2 ≤ a ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge aPositive aLeOne (by norm_num)
  have squareLower : (1 / 4 : ℝ) ≤ a ^ 2 := calc
    _ = (1 / 2 : ℝ) ^ 2 := by norm_num
    _ ≤ _ := (sq_le_sq₀ (by norm_num) aPositive.le).mpr aHalf
  have numerator : 1 - a ^ 2 ≤ 2 * x := by dsimp only [a]; nlinarith only [sq_nonneg x]
  change (a ^ ((3 : ℝ) / 2))⁻¹ ≤ 1 + 8 / Z
  calc
    _ ≤ (a ^ 2)⁻¹ := inv_anti₀ (pow_pos aPositive 2) powerOrder
    _ = 1 + (1 - a ^ 2) / a ^ 2 := by
      field_simp [pow_ne_zero _ aPositive.ne']
      ring
    _ ≤ 1 + (2 * x) / (1 / 4 : ℝ) := add_le_add le_rfl
      ((div_le_div_of_nonneg_right numerator (sq_nonneg a)).trans
        (div_le_div_of_nonneg_left (mul_nonneg zero_le_two xNonneg) (by norm_num) squareLower))
    _ = _ := by dsimp only [x]; ring

/-- Eq. (5)'s central dual error is bounded by twice 2⁻ʰ. -/
theorem centralDualError_le {h : ℕ} {σ B s : ℝ} (P : PeelScales h σ B s) :
    centralDualError σ B ≤ 2 * (1 / (2 : ℝ) ^ h) := by
  have rankTwo : (2 : ℝ) ≤ (h : ℝ) := by linarith only [P.rank_real_large]
  have rankNonnegative : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
  have productNonnegative : 0 ≤ σ * B := mul_nonneg P.sigmaPositive.le P.B_positive.le
  have rankProduct : (h : ℝ) ≤ σ * B :=
    (rank_le_width_product P).trans_eq (mul_comm B σ)
  have rate : (h : ℝ) ≤ (σ * B / Real.sqrt 2) ^ 2 := calc
    _ ≤ (h : ℝ) ^ 2 / 2 := (le_div_iff₀ zero_lt_two).mpr (by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left rankTwo rankNonnegative)
    _ ≤ (σ * B) ^ 2 / 2 := div_le_div_of_nonneg_right
      ((sq_le_sq₀ rankNonnegative productNonnegative).mpr rankProduct) zero_le_two
    _ = _ := by rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ (2 : ℝ) ^ (1 - (h : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_left rate 1)
    _ = _ := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast]
      ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual lower bound for Z in (126), from Poisson and the
zero term at width 1/σ. No upper bound on covolume is assumed. -/
theorem theta_lower_eq_126 (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {B σ : ℝ} (BPositive : 0 < B) (σPositive : 0 < σ)
    (dualMass : theta (integralDual L) σ 0 ≤ 2) :
    (B * σ) ^ Module.finrank ℝ E / 2 ≤ theta L B 0 := by
  let X := B * σ
  let Z := theta L B 0
  have XPositive : 0 < X := mul_pos BPositive σPositive
  have ZPositive : 0 < Z := zero_lt_one.trans_le (one_le_theta L BPositive)
  have wide : B / X = 1 / σ := by dsimp only [X]; field_simp [BPositive.ne', σPositive.ne']
  have dualWidth : X / B = σ := by
    dsimp only [X]
    rw [mul_comm B, mul_div_cancel_right₀ _ BPositive.ne']
  have ratio := theta_rescale_ratio_le L BPositive XPositive
  rw [wide, dualWidth] at ratio
  have estimate : 1 / Z ≤ X ^ (-(Module.finrank ℝ E : ℤ)) * 2 :=
    ((div_le_div_of_nonneg_right (one_le_theta L (one_div_pos.mpr σPositive)) ZPositive.le).trans
      ratio).trans (mul_le_mul_of_nonneg_left dualMass (zpow_nonneg XPositive.le _))
  rw [zpow_neg, zpow_natCast] at estimate
  have scaled := (div_le_iff₀ ZPositive).mp estimate
  have pos : 0 < X ^ Module.finrank ℝ E := pow_pos XPositive _
  change X ^ Module.finrank ℝ E / 2 ≤ Z
  calc
    _ ≤ ((X ^ Module.finrank ℝ E)⁻¹ * 2 * Z) * (X ^ Module.finrank ℝ E / 2) := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right scaled (div_nonneg pos.le zero_le_two))
    _ = _ := by field_simp [pos.ne']

/-- The complete multiplicative correction in the central reduction is
at most 1+50·2⁻ʰ under the actual source scales and dual mass bound. -/
theorem central_correction_le_explicit (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (dualMass : theta (integralDual L) σ 0 ≤ 2) :
    let h := Module.finrank ℝ E
    let Z := theta L B 0
    (1 + centralDualError σ B) / (1 - 1 / Z) ^ ((3 : ℝ) / 2) ≤
      1 + 50 * (1 / (2 : ℝ) ^ h) := by
  intro h Z
  let u := 1 / (2 : ℝ) ^ h
  let correction := (1 - 1 / Z) ^ ((3 : ℝ) / 2)
  have rankTwo : 2 ≤ h := (by decide : 2 ≤ 8192).trans P.rankLarge
  have realRankTwo : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast rankTwo
  have largeMass : (2 : ℝ) ^ h / 2 ≤ Z :=
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ zero_le_two (realRankTwo.trans (rank_le_width_product P)) h) zero_le_two).trans
        (theta_lower_eq_126 L P.B_positive P.sigmaPositive dualMass)
  have fourLe : (4 : ℝ) ≤ (2 : ℝ) ^ h := by
    calc
      _ = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) rankTwo
  have ZLarge : 2 ≤ Z := (show (2 : ℝ) ≤ (2 : ℝ) ^ h / 2 from
    (le_div_iff₀ zero_lt_two).mpr (by norm_num; exact fourLe)).trans largeMass
  have reciprocal : 1 / Z ≤ 2 * u := calc
    _ ≤ 1 / ((2 : ℝ) ^ h / 2) :=
      div_le_div_of_nonneg_left zero_le_one (div_pos (pow_pos zero_lt_two _) zero_lt_two) largeMass
    _ = _ := by rw [div_div_eq_mul_div]; dsimp only [u]; ring
  have inverseBound : correction⁻¹ ≤ 1 + 16 * u :=
    (inverse_sampling_correction_le ZLarge).trans (add_le_add le_rfl (by
      calc
        8 / Z = 8 * (1 / Z) := by ring
        _ ≤ 8 * (2 * u) := mul_le_mul_of_nonneg_left reciprocal (by norm_num)
        _ = _ := by ring))
  have uNonnegative : 0 ≤ u := div_nonneg zero_le_one (pow_nonneg zero_le_two _)
  have uLeOne : u ≤ 1 := (div_le_iff₀ (pow_pos zero_lt_two h)).mpr
    (by simpa only [one_mul] using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := h)))
  have correctionNonnegative : 0 ≤ correction := Real.rpow_nonneg
    (sub_nonneg.mpr ((div_le_iff₀ (zero_lt_two.trans_le ZLarge)).mpr
      (by linarith only [ZLarge]))) _
  change (1 + centralDualError σ B) / correction ≤ 1 + 50 * u
  calc
    _ = (1 + centralDualError σ B) * correction⁻¹ := div_eq_mul_inv _ _
    _ ≤ (1 + 2 * u) * (1 + 16 * u) :=
      mul_le_mul (add_le_add le_rfl (centralDualError_le P)) inverseBound
        (inv_nonneg.mpr correctionNonnegative) (add_nonneg zero_le_one (mul_nonneg zero_le_two uNonnegative))
    _ = 1 + 18 * u + 32 * u ^ 2 := by ring
    _ ≤ _ := by
      have squareLe : u ^ 2 ≤ u := by rw [pow_two]; exact mul_le_of_le_one_right uNonnegative uLeOne
      linarith only [squareLe]

/-- The source's central comparison with the uniform error made numeric,
still before bounding the remaining central kernel integral. -/
theorem central_sampling_contribution_explicit (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L] {σ B s : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s)
    (dualMass : theta (integralDual L) σ 0 ≤ 2) :
    let h := Module.finrank ℝ E
    let Z := theta L B 0
    let W := sampleNormalizer L B
    let radius := Real.sqrt ((h : ℝ) / (2 * Real.pi))
    Z / (s * W) * (∫ τ in centralWindow B s, windingJointMass L B s τ / Z) ≤
      (1 + 50 * (1 / (2 : ℝ) ^ h)) * (radius * ∫ u in (-1 : ℝ)..(1 : ℝ), centralKernel L σ u) := by
  intro h Z W radius
  have intNonnegative : 0 ≤ ∫ u in (-1 : ℝ)..(1 : ℝ), centralKernel L σ u :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (centralKernel_nonneg L σ)
  exact (central_sampling_contribution_eq_twelve L P dualMass).trans
    (mul_le_mul_of_nonneg_right (central_correction_le_explicit L P dualMass)
      (mul_nonneg (Real.sqrt_nonneg _) intNonnegative))

end
end KiwiLean.R189.WindingCentralErrors
