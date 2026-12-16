module

public import KiwiLean.R189.WindingMinimumScale
public import KiwiLean.R189.WindingBandIntegral

@[expose] public section

/-!
# R189: the scale conditions and the large-X outside integral

The source chooses σ≤1/h, σ⁻⁵≤B≤σ⁻⁹ and s=σ exp(-100/h).
The concrete rank threshold already used for (6) gives
σ/2≤s≤σ, B/s≤2σ⁻¹⁰, and the two small-band width conditions.
The exact least-scale upper bound also guarantees X/B≤σ
throughout the outside region.

For X≥σ⁻², the width σX has reciprocal at most σ. Poisson
at σX bounds its mass by 20(σX)^h. In (11) the X^h cancels
and the dual mass is at most two. The actual normalized
integrand is thus at most 40σ^h on the large-X outside set.
-/

namespace KiwiLean.R189.WindingOutsideScales

open Set MeasureTheory Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.WindingMassComparison
open KiwiLean.R189.WindingMinimumScale KiwiLean.R189.WindingBandIntegral
open KiwiLean.R189.IntermediateScaleGaussian

open scoped ENNReal

noncomputable section

local notation "leftEnd" => (-(1 / 2) : ℝ)
local notation "rightEnd" => (1 / 2 : ℝ)

/-- The rank and positive scalar choices in (4) and the peeling lemma.
The actual lattice mass and covolume conditions remain separate. -/
structure PeelScales (h : ℕ) (σ B s : ℝ) : Prop where
  rankLarge : 8192 ≤ h
  sigmaPositive : 0 < σ
  sigmaRank : σ ≤ 1 / (h : ℝ)
  BLower : 1 / σ ^ 5 ≤ B
  BUpper : B ≤ 1 / σ ^ 9
  sDefinition : s = σ * Real.exp (-(100 / (h : ℝ)))

namespace PeelScales

variable {h : ℕ} {σ B s : ℝ} (P : PeelScales h σ B s)
include P

theorem rank_real_large : (8192 : ℝ) ≤ (h : ℝ) := by exact_mod_cast P.rankLarge

theorem rank_real_positive : (0 : ℝ) < (h : ℝ) := by linarith only [P.rank_real_large]

theorem sigma_half : σ ≤ 1 / 2 :=
  P.sigmaRank.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by linarith only [P.rank_real_large]))

theorem B_positive : 0 < B :=
  (div_pos zero_lt_one (pow_pos P.sigmaPositive 5)).trans_le P.BLower

theorem s_positive : 0 < s := by
  rw [P.sDefinition]
  exact mul_pos P.sigmaPositive (Real.exp_pos _)

theorem s_le_sigma : s ≤ σ := by
  rw [P.sDefinition]
  exact mul_le_of_le_one_right P.sigmaPositive.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (by norm_num) (Nat.cast_nonneg _))))

theorem sigma_div_two_le_s : σ / 2 ≤ s := by
  have cutoff : (100 : ℝ) / (h : ℝ) ≤ 1 / 2 :=
    (div_le_iff₀ P.rank_real_positive).mpr (by linarith only [P.rank_real_large])
  have expLower : (1 / 2 : ℝ) ≤ Real.exp (-(100 / (h : ℝ))) :=
    (by linarith only [cutoff] : (1 / 2 : ℝ) ≤ -(100 / (h : ℝ)) + 1).trans (Real.add_one_le_exp _)
  rw [P.sDefinition]
  calc
    _ = σ * (1 / 2 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left expLower P.sigmaPositive.le

theorem B_div_s_le : B / s ≤ 2 / σ ^ 10 := by
  calc
    _ ≤ (1 / σ ^ 9) / s := div_le_div_of_nonneg_right P.BUpper P.s_positive.le
    _ ≤ (1 / σ ^ 9) / (σ / 2) :=
      div_le_div_of_nonneg_left (div_nonneg zero_le_one (pow_nonneg P.sigmaPositive.le _))
        (div_pos P.sigmaPositive (by norm_num)) P.sigma_div_two_le_s
    _ = _ := by
      field_simp [P.sigmaPositive.ne']

/-- Every upper endpoint allowed in §2.3 has Ys/B<1. -/
theorem band_radius_lt_one {Y : ℝ} (YUpper : Y ≤ 2 / σ ^ 2) : Y * s / B < 1 := by
  have quarter : σ ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ P.sigmaPositive.le P.sigma_half 4
  calc
    _ ≤ ((2 / σ ^ 2) * σ) / B :=
      div_le_div_of_nonneg_right (mul_le_mul YUpper P.s_le_sigma P.s_positive.le
        (div_nonneg zero_le_two (sq_nonneg _))) P.B_positive.le
    _ ≤ ((2 / σ ^ 2) * σ) / (1 / σ ^ 5) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (div_nonneg zero_le_two (sq_nonneg _)) P.sigmaPositive.le)
        (div_pos zero_lt_one (pow_pos P.sigmaPositive 5)) P.BLower
    _ = 2 * σ ^ 4 := by
      field_simp [P.sigmaPositive.ne']
    _ < _ := by linarith only [quarter]

/-- The same upper endpoints have reciprocal-side width Y/B≤σ. -/
theorem band_dual_width_le {Y : ℝ} (YUpper : Y ≤ 2 / σ ^ 2) : Y / B ≤ σ := by
  have square : σ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ P.sigmaPositive.le P.sigma_half 2
  calc
    _ ≤ (2 / σ ^ 2) / B := div_le_div_of_nonneg_right YUpper P.B_positive.le
    _ ≤ (2 / σ ^ 2) / (1 / σ ^ 5) :=
      div_le_div_of_nonneg_left (div_nonneg zero_le_two (sq_nonneg _))
        (div_pos zero_lt_one (pow_pos P.sigmaPositive 5)) P.BLower
    _ = 2 * σ ^ 3 := by
      field_simp [P.sigmaPositive.ne']
    _ = σ * (2 * σ ^ 2) := by ring
    _ ≤ σ * 1 := mul_le_mul_of_nonneg_left (by linarith only [square]) P.sigmaPositive.le
    _ = _ := mul_one _

/-- The exact upper bound √(2B/s) of a smallest X, divided by B,
lies below σ under the source parameters. -/
theorem upper_scale_dual_width_le : Real.sqrt (2 * B / s) / B ≤ σ := by
  have BsLower : (1 / σ ^ 5) * (σ / 2) ≤ B * s :=
    mul_le_mul P.BLower P.sigma_div_two_le_s (div_nonneg P.sigmaPositive.le (by norm_num)) P.B_positive.le
  have lowerPositive : 0 < (1 / σ ^ 5) * (σ / 2) :=
    mul_pos (div_pos zero_lt_one (pow_pos P.sigmaPositive 5)) (div_pos P.sigmaPositive (by norm_num))
  have square : σ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ P.sigmaPositive.le P.sigma_half 2
  apply (sq_le_sq₀ (div_nonneg (Real.sqrt_nonneg _) P.B_positive.le) P.sigmaPositive.le).mp
  calc
    _ = 2 / (B * s) := by
      rw [div_pow, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two P.B_positive.le) P.s_positive.le)]
      field_simp [P.B_positive.ne', P.s_positive.ne']
    _ ≤ 2 / ((1 / σ ^ 5) * (σ / 2)) :=
      div_le_div_of_nonneg_left zero_le_two lowerPositive BsLower
    _ = 4 * σ ^ 4 := by
      field_simp [P.sigmaPositive.ne']
      ring
    _ = σ ^ 2 * (4 * σ ^ 2) := by ring
    _ ≤ σ ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith only [square]) (sq_nonneg _)
    _ = _ := mul_one _

theorem minimum_dual_width_le {τ : ℝ} (outside : s / B < |τ|) (unit : |τ| ≤ 1 / 2) :
    minimumX B s τ / B ≤ σ :=
  (div_le_div_of_nonneg_right
    (minimumX_bounds_off_central P.B_positive P.s_positive outside unit).2 P.B_positive.le).trans
      P.upper_scale_dual_width_le

end PeelScales

/-- The portion of the unit window outside the small central interval. -/
def outsideWindow (B s : ℝ) : Set ℝ :=
  Icc leftEnd rightEnd ∩ {τ | s / B < |τ|}

/-- The large-X half of the outside region in §2.3. -/
def largeOutsideWindow (B s σ : ℝ) : Set ℝ :=
  outsideWindow B s ∩ minimumX B s ⁻¹' Ici (1 / σ ^ 2)

/-- The complementary small-X half of the outside region. -/
def smallOutsideWindow (B s σ : ℝ) : Set ℝ :=
  outsideWindow B s ∩ minimumX B s ⁻¹' Iio (1 / σ ^ 2)

theorem measurable_outsideWindow (B s : ℝ) : MeasurableSet (outsideWindow B s) :=
  measurableSet_Icc.inter (measurableSet_lt measurable_const continuous_abs.measurable)

theorem measurable_largeOutsideWindow {B s σ : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) :
    MeasurableSet (largeOutsideWindow B s σ) :=
  (measurable_outsideWindow B s).inter (measurable_minimumX BPositive sPositive measurableSet_Ici)

theorem measurable_smallOutsideWindow {B s σ : ℝ} (BPositive : 0 < B) (sPositive : 0 < s) :
    MeasurableSet (smallOutsideWindow B s σ) :=
  (measurable_outsideWindow B s).inter (measurable_minimumX BPositive sPositive measurableSet_Iio)

theorem large_small_outside_disjoint (B s σ : ℝ) :
    Disjoint (largeOutsideWindow B s σ) (smallOutsideWindow B s σ) := by
  refine Set.disjoint_left.mpr fun τ large small => ?_
  exact (not_lt_of_ge large.2) small.2

theorem outside_eq_large_union_small (B s σ : ℝ) :
    outsideWindow B s = largeOutsideWindow B s σ ∪ smallOutsideWindow B s σ := by
  ext τ
  constructor
  · intro outside
    rcases le_or_gt (1 / σ ^ 2) (minimumX B s τ) with large | small
    · exact Or.inl ⟨outside, large⟩
    · exact Or.inr ⟨outside, small⟩
  · rintro (⟨outside, _⟩ | ⟨outside, _⟩) <;> exact outside

theorem unit_window_measure_ne_top : volume (Icc leftEnd rightEnd) ≠ ∞ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

theorem unit_window_real_measure : volume.real (Icc leftEnd rightEnd) = 1 := by
  rw [Real.volume_real_Icc_of_le (by norm_num : leftEnd ≤ rightEnd)]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

/-- The pointwise large-X estimate, with the dual factor of two included. -/
theorem winding_ratio_largeOutside_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ B s τ : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (dualMass : theta (integralDual L) σ 0 ≤ 2)
    (τLarge : τ ∈ largeOutsideWindow B s σ) :
    windingJointMass L B s τ / theta L B 0 ≤ 40 * σ ^ Module.finrank ℝ E := by
  let : DiscreteTopology (integralDual L) := integralDual_discrete L
  let X := minimumX B s τ
  have XLarge : 1 / σ ^ 2 ≤ X := τLarge.2
  have XPositive : 0 < X := (div_pos zero_lt_one (sq_pos_of_ne_zero P.sigmaPositive.ne')).trans_le XLarge
  have XDualWidth : X / B ≤ σ :=
    P.minimum_dual_width_le τLarge.1.2 (abs_le.mpr τLarge.1.1)
  obtain ⟨q, p, primitive, scaleEq⟩ := minimumX_attained_primitive P.B_positive P.s_positive τ
  have normalized :
      windingJointMass L B s τ / theta L B 0 ≤
        X ^ (-(Module.finrank ℝ E : ℤ)) * theta (integralDual L) (X / B) 0 * theta L (s * X) 0 := by
    have h := winding_mass_bound_eq_eleven L P.B_positive P.s_positive τ primitive
    simpa only [scaleEq] using h.1.trans h.2
  have dualUpper : theta (integralDual L) (X / B) 0 ≤ 2 :=
    (theta_mono_width (integralDual L) (div_pos XPositive P.B_positive) XDualWidth).trans dualMass
  have σXleReciprocal : 1 / σ ≤ σ * X := by
    calc
      _ = σ * (1 / σ ^ 2) := by
        field_simp [P.sigmaPositive.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left XLarge P.sigmaPositive.le
  have reciprocalLe : (σ * X)⁻¹ ≤ σ := by
    simpa only [one_div, inv_inv] using (inv_anti₀ (one_div_pos.mpr P.sigmaPositive) σXleReciprocal)
  have primalUpper : theta L (s * X) 0 ≤ 20 * (σ * X) ^ Module.finrank ℝ E :=
    (theta_mono_width L (mul_pos P.s_positive XPositive)
      (mul_le_mul_of_nonneg_right P.s_le_sigma XPositive.le)).trans
        (theta_terminal_width_bound L (mul_pos P.sigmaPositive XPositive) reciprocalLe covolumeLower dualMass)
  calc
    _ ≤ X ^ (-(Module.finrank ℝ E : ℤ)) * theta (integralDual L) (X / B) 0 * theta L (s * X) 0 :=
      normalized
    _ ≤ X ^ (-(Module.finrank ℝ E : ℤ)) * 2 * (20 * (σ * X) ^ Module.finrank ℝ E) :=
      mul_le_mul (mul_le_mul_of_nonneg_left dualUpper (zpow_nonneg XPositive.le _)) primalUpper
        (tsum_nonneg fun _ => Real.exp_nonneg _) (mul_nonneg (zpow_nonneg XPositive.le _) zero_le_two)
    _ = _ := by
      rw [zpow_neg, zpow_natCast, mul_pow]
      field_simp [pow_ne_zero _ XPositive.ne']
      ring

/-- Large-X outside integral, with the exact 40σ^h bound and unit
interval length. The potentially large factor B/s is not hidden here. -/
theorem integral_winding_ratio_largeOutside_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (dualMass : theta (integralDual L) σ 0 ≤ 2) :
    (∫ τ in largeOutsideWindow B s σ, windingJointMass L B s τ / theta L B 0) ≤
      40 * σ ^ Module.finrank ℝ E := by
  let C := 40 * σ ^ Module.finrank ℝ E
  have subset : largeOutsideWindow B s σ ⊆ Icc leftEnd rightEnd := fun _ h => h.1.1
  have finite := measure_ne_top_of_subset subset unit_window_measure_ne_top
  have integrable := (winding_ratio_integrable_unit L P.B_positive P.s_positive).mono_set subset
  have measureLe : volume.real (largeOutsideWindow B s σ) ≤ 1 :=
    (measureReal_mono subset unit_window_measure_ne_top).trans_eq unit_window_real_measure
  have CNonnegative : 0 ≤ C := mul_nonneg (by norm_num) (pow_nonneg P.sigmaPositive.le _)
  calc
    _ ≤ ∫ _τ in largeOutsideWindow B s σ, C :=
      setIntegral_mono_on integrable (integrableOn_const finite)
        (measurable_largeOutsideWindow P.B_positive P.s_positive)
        (fun _ h => winding_ratio_largeOutside_le L P covolumeLower dualMass h)
    _ = volume.real (largeOutsideWindow B s σ) * C := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 * C := mul_le_mul_of_nonneg_right measureLe CNonnegative
    _ = _ := one_mul _

end
end KiwiLean.R189.WindingOutsideScales
