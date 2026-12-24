module

public import KiwiLean.R189.WindingRationalWindows
public import KiwiLean.R189.WindingExpectation
public import KiwiLean.R189.IntermediateScaleGaussian

@[expose] public section

/-!
# R189: a direct outside-band integral bound

On a band A≤X≤Y witnessed by a coprime integer pair, the first
Gaussian factor in (11) is controlled by width Y/B on the dual.
The product X⁻ʰ θ_(sX)(L) is nonincreasing, so evaluate it at A.
The small-X interval cover gives a finite, explicit integral bound.

On the source's dyadic grid and under (4), the bound becomes
240·Y²·s/B·A^(-0.49h). No choice of a shortest pair, summation over
all bands, central estimate, or final contraction is made here.
-/

namespace KiwiLean.R189.WindingBandIntegral

open Set MeasureTheory Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.WindingMassComparison
open KiwiLean.R189.WindingRationalWindows KiwiLean.R189.WindingExpectation
open KiwiLean.R189.IntermediateScaleGaussian

open scoped ENNReal

noncomputable section

local notation "leftEnd" => (-(1 / 2) : ℝ)
local notation "rightEnd" => (1 / 2 : ℝ)

/-- A band is witnessed by a coprime pair. No selection function for
minimizers is needed to control the integral on this larger set. -/
def coprimeBandWindow (B s A Y : ℝ) : Set ℝ :=
  {τ | τ ∈ Icc leftEnd rightEnd ∧
    ∃ q p : ℤ, IsCoprime q p ∧ A ≤ windingScale B s τ q p ∧ windingScale B s τ q p ≤ Y}

theorem coprimeBand_subset_smallX (B s A Y : ℝ) :
    coprimeBandWindow B s A Y ⊆ smallXWindow B s Y := by
  intro τ h
  obtain ⟨unit, q, p, primitive, _, scaleLe⟩ := h
  exact ⟨unit, q, p, primitive.ne_zero_or_ne_zero, scaleLe⟩

theorem measurable_coprimeBandWindow (B s A Y : ℝ) :
    MeasurableSet (coprimeBandWindow B s A Y) := by
  have repr : coprimeBandWindow B s A Y = Icc leftEnd rightEnd ∩
      ⋃ q : ℤ, ⋃ p : ℤ, {τ | IsCoprime q p ∧ A ≤ windingScale B s τ q p ∧
        windingScale B s τ q p ≤ Y} := by
    ext τ
    simp only [coprimeBandWindow, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
  rw [repr]
  refine measurableSet_Icc.inter (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun p => ?_)
  by_cases h : IsCoprime q p
  · have above : IsClosed {τ | A ≤ windingScale B s τ q p} :=
      isClosed_le continuous_const (windingScale_continuous B s q p)
    have below : IsClosed {τ | windingScale B s τ q p ≤ Y} :=
      isClosed_le (windingScale_continuous B s q p) continuous_const
    have bandIsInter :
        {τ | IsCoprime q p ∧ A ≤ windingScale B s τ q p ∧ windingScale B s τ q p ≤ Y} =
          {τ | A ≤ windingScale B s τ q p} ∩ {τ | windingScale B s τ q p ≤ Y} := by
      ext τ
      simp only [mem_ofPred_eq, mem_inter_iff, h, true_and]
    rw [bandIsInter]
    exact above.measurableSet.inter below.measurableSet
  · simp [h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Rewrite the normalized monotonicity from Poisson at the exact scale
factor X used in (11). -/
theorem inverse_rank_mul_theta_antitone (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {s A X : ℝ}
    (sPositive : 0 < s) (APositive : 0 < A) (scaleOrder : A ≤ X) :
    X ^ (-(Module.finrank ℝ E : ℤ)) * theta L (s * X) 0 ≤
      A ^ (-(Module.finrank ℝ E : ℤ)) * theta L (s * A) 0 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have XPositive := APositive.trans_le scaleOrder
  have normalized := theta_normalized_antitone L (mul_pos sPositive APositive)
    (mul_pos sPositive XPositive) (mul_le_mul_of_nonneg_left scaleOrder sPositive.le)
  have scaleIdentity (r : ℝ) (rPositive : 0 < r) :
      r ^ (-(Module.finrank ℝ E : ℤ)) * theta L (s * r) 0 =
        s ^ Module.finrank ℝ E * (theta L (s * r) 0 / (s * r) ^ Module.finrank ℝ E) := by
    rw [zpow_neg, zpow_natCast, mul_pow]
    field_simp [pow_ne_zero _ sPositive.ne', pow_ne_zero _ rPositive.ne']
  rw [scaleIdentity X XPositive, scaleIdentity A APositive]
  exact mul_le_mul_of_nonneg_left normalized (pow_nonneg sPositive.le _)

/-- The pointwise bound for the true normalized winding mass on a band. -/
theorem winding_ratio_le_on_band (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {B s A Y τ : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) (APositive : 0 < A)
    (τBand : τ ∈ coprimeBandWindow B s A Y) :
    windingJointMass L B s τ / theta L B 0 ≤
      A ^ (-(Module.finrank ℝ E : ℤ)) * theta L (s * A) 0 * theta (integralDual L) (Y / B) 0 := by
  let : DiscreteTopology (integralDual L) := integralDual_discrete L
  obtain ⟨_, q, p, primitive, lower, upper⟩ := τBand
  let X := windingScale B s τ q p
  have XPositive : 0 < X := APositive.trans_le lower
  have first := winding_mass_bound_eq_eleven L BPositive sPositive τ primitive
  have dualOrder : theta (integralDual L) (X / B) 0 ≤ theta (integralDual L) (Y / B) 0 :=
    theta_mono_width (integralDual L) (div_pos XPositive BPositive)
      (div_le_div_of_nonneg_right upper BPositive.le)
  calc
    _ ≤ X ^ (-(Module.finrank ℝ E : ℤ)) * theta (integralDual L) (X / B) 0 * theta L (s * X) 0 :=
      first.1.trans first.2
    _ = (X ^ (-(Module.finrank ℝ E : ℤ)) * theta L (s * X) 0) *
        theta (integralDual L) (X / B) 0 := by ring
    _ ≤ _ := mul_le_mul (inverse_rank_mul_theta_antitone L sPositive APositive lower) dualOrder
      (tsum_nonneg fun _ => Real.exp_nonneg _)
      (mul_nonneg (zpow_nonneg APositive.le _) (tsum_nonneg fun _ => Real.exp_nonneg _))

/-- The folded full winding mass, divided by Z, is genuinely integrable
on the unit window. No probability-bound or shell hypothesis is used. -/
theorem winding_ratio_integrable_unit (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {B s : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) :
    IntegrableOn (fun τ => windingJointMass L B s τ / theta L B 0) (Icc leftEnd rightEnd) volume := by
  have fold (τ : ℝ) :
      (∑' v : L, foldedTerm B s v τ) = windingJointMass L B s τ :=
    (windingPairWeight_sum_by_v L BPositive sPositive τ).tsum_eq.symm
  have h := (foldedTerm_integral_exchange L (Function.Embedding.refl L) BPositive sPositive).1
  change IntervalIntegrable (fun τ => ∑' v : L, foldedTerm B s v τ) volume leftEnd rightEnd at h
  simp only [fold] at h
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : leftEnd ≤ rightEnd)).mp
  simpa only [div_eq_mul_inv] using h.mul_const (theta L B 0)⁻¹

/-- Direct integral of the actual normalized E(τ)/Z on one rational band. -/
theorem integral_winding_ratio_coprimeBand_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {B s A Y : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) (APositive : 0 < A)
    (YOne : 1 ≤ Y) (radiusSmall : Y * s / B < 1) :
    (∫ τ in coprimeBandWindow B s A Y, windingJointMass L B s τ / theta L B 0) ≤
      (6 * Y ^ 2 * s / B) *
        (A ^ (-(Module.finrank ℝ E : ℤ)) * theta L (s * A) 0 * theta (integralDual L) (Y / B) 0) := by
  let band := coprimeBandWindow B s A Y
  let C := A ^ (-(Module.finrank ℝ E : ℤ)) * theta L (s * A) 0 * theta (integralDual L) (Y / B) 0
  have intoSmall := coprimeBand_subset_smallX B s A Y
  have finiteBand : volume band ≠ ∞ :=
    measure_ne_top_of_subset intoSmall (smallXWindow_ne_top B s Y)
  have measureBound : volume.real band ≤ 6 * Y ^ 2 * s / B :=
    (measureReal_mono intoSmall (smallXWindow_ne_top B s Y)).trans
      (smallXWindow_real_measure_le BPositive sPositive YOne radiusSmall)
  have intBand : IntegrableOn (fun τ => windingJointMass L B s τ / theta L B 0) band volume :=
    (winding_ratio_integrable_unit L BPositive sPositive).mono_set (fun _ h => h.1)
  have CNonnegative : 0 ≤ C :=
    mul_nonneg (mul_nonneg (zpow_nonneg APositive.le _) (tsum_nonneg fun _ => Real.exp_nonneg _))
      (tsum_nonneg fun _ => Real.exp_nonneg _)
  change (∫ τ in band, windingJointMass L B s τ / theta L B 0) ≤ (6 * Y ^ 2 * s / B) * C
  calc
    _ ≤ ∫ _τ in band, C :=
      setIntegral_mono_on intBand (integrableOn_const finiteBand) (measurable_coprimeBandWindow _ _ _ _)
        (fun _ h => winding_ratio_le_on_band L BPositive sPositive APositive h)
    _ = volume.real band * C := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right measureBound CNonnegative

variable [MeasurableSpace E] [BorelSpace E]

/-- Apply the literal intermediate scale estimate (6) to a direct
band integral. The constant 240 is the product of 6, 20, and 2. -/
theorem integral_winding_ratio_dyadic_band_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {B s σ Y : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) (σPositive : 0 < σ)
    (sLeσ : s ≤ σ) (rankLarge : 8192 ≤ Module.finrank ℝ E)
    (σRank : σ ≤ 1 / (Module.finrank ℝ E : ℝ))
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (initialMass : theta L σ 0 ≤ 2) (dualMass : theta (integralDual L) σ 0 ≤ 2)
    (YOne : 1 ≤ Y) (radiusSmall : Y * s / B < 1) (dualWidth : Y / B ≤ σ)
    {j : ℕ} (jLe : j ≤ scaleCount σ) :
    let A := (2 : ℝ) ^ ((j : ℝ) / 2)
    (∫ τ in coprimeBandWindow B s A Y, windingJointMass L B s τ / theta L B 0) ≤
      240 * Y ^ 2 * s / B * A ^ (-(49 / 100 : ℝ) * (Module.finrank ℝ E : ℝ)) := by
  intro A
  let : DiscreteTopology (integralDual L) := integralDual_discrete L
  let h := (Module.finrank ℝ E : ℝ)
  have APositive : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have YPositive : 0 < Y := zero_lt_one.trans_le YOne
  have primalOrder : s * A ≤ dyadicWidth σ j := by
    have leWidth := mul_le_mul_of_nonneg_right sLeσ APositive.le
    change s * A ≤ A * σ
    exact leWidth.trans_eq (mul_comm _ _)
  have primalBound : theta L (s * A) 0 ≤ 20 * A ^ ((51 / 100 : ℝ) * h) :=
    (theta_mono_width L (mul_pos sPositive APositive) primalOrder).trans
      (theta_intermediate_width_eq_six L σPositive rankLarge σRank covolumeLower initialMass dualMass jLe)
  have dualBound : theta (integralDual L) (Y / B) 0 ≤ 2 :=
    (theta_mono_width (integralDual L) (div_pos YPositive BPositive) dualWidth).trans dualMass
  have factorNonnegative : 0 ≤ 6 * Y ^ 2 * s / B :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Y)) sPositive.le) BPositive.le
  calc
    _ ≤ (6 * Y ^ 2 * s / B) *
        (A ^ (-(Module.finrank ℝ E : ℤ)) * theta L (s * A) 0 * theta (integralDual L) (Y / B) 0) :=
      integral_winding_ratio_coprimeBand_le L BPositive sPositive APositive YOne radiusSmall
    _ ≤ (6 * Y ^ 2 * s / B) * (A ^ (-(Module.finrank ℝ E : ℤ)) * (20 * A ^ ((51 / 100 : ℝ) * h)) * 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left primalBound (zpow_nonneg APositive.le _)) dualBound
          (tsum_nonneg fun _ => Real.exp_nonneg _)
          (mul_nonneg (zpow_nonneg APositive.le _) (mul_nonneg (by norm_num) (Real.rpow_nonneg APositive.le _))))
        factorNonnegative
    _ = _ := by
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast A (Module.finrank ℝ E),
        ← Real.rpow_neg APositive.le]
      change (6 * Y ^ 2 * s / B) * (A ^ (-h) * (20 * A ^ ((51 / 100 : ℝ) * h)) * 2) =
        240 * Y ^ 2 * s / B * A ^ (-(49 / 100 : ℝ) * h)
      have merge : A ^ (-h) * A ^ ((51 / 100 : ℝ) * h) = A ^ (-(49 / 100 : ℝ) * h) := by
        rw [← Real.rpow_add APositive]
        congr 1
        ring
      calc
        _ = 240 * Y ^ 2 * s / B * (A ^ (-h) * A ^ ((51 / 100 : ℝ) * h)) := by ring
        _ = _ := by rw [merge]

end
end KiwiLean.R189.WindingBandIntegral
