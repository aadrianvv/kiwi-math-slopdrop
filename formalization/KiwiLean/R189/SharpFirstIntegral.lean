import KiwiLean.R189.SharpFirstBands
import KiwiLean.R189.SharpSecondIntegral

/-!
# R189 small peels: the actual clipped first outside integral

In SMALL-PEELS.md §1.3, lines 155–173, the dual theta is evaluated
at the actual X/B≤σ. Only the measure of the level set is charged
at its larger upper band endpoint Y. This distinction is essential:
Y/B need not be ≤σ, even when X/B≤σ.
-/

noncomputable section

open MeasureTheory Module Set
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.WindingMassComparison
open KiwiLean.R189.WindingMinimumScale KiwiLean.R189.WindingRationalWindows
open KiwiLean.R189.WindingBandIntegral KiwiLean.R189.WindingOutsideScales
open KiwiLean.R189.WindingOutsideIntegral KiwiLean.R189.WindingContractionArithmetic
open KiwiLean.R189.IntermediateScaleGaussian KiwiLean.R189.SharpDyadicGrid
open KiwiLean.R189.SharpPeelScales KiwiLean.R189.SharpSecondIntegral
open KiwiLean.R189.SharpFirstBands

namespace KiwiLean.R189.SharpFirstIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Actual clipped comparison: pointwise X≤Bσ, with the primal
normalized Gaussian evaluated at the smaller grid point A. -/
theorem sharp_clipped_band_ratio_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {σ B s τ : ℝ}
    (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192) (bPositive : 0 < B)
    (sPositive : 0 < s) (sLe : s ≤ σ)
    (detLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2)
    {j : ℕ} (jLe : j ≤ scaleCount σ) {a b : ℤ} (primitive : IsCoprime a b)
    (aboveGrid : (2 : ℝ) ^ ((j : ℝ) / 2) ≤ windingScale B s τ a b)
    (clipped : windingScale B s τ a b ≤ B * σ) :
    windingJointMass L B s τ / theta L B 0 ≤
      40 * ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ (-(49 / 100 : ℝ) * (Module.finrank ℝ E : ℝ)) := by
  let H := (Module.finrank ℝ E : ℝ)
  let A := (2 : ℝ) ^ ((j : ℝ) / 2)
  let X := windingScale B s τ a b
  let : DiscreteTopology (integralDual L) := integralDual_discrete L
  have aPositive : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have xPositive := aPositive.trans_le aboveGrid
  have primalOrder : s * A ≤ dyadicWidth σ j := by
    change s * A ≤ A * σ
    exact (mul_le_mul_of_nonneg_right sLe aPositive.le).trans_eq (mul_comm _ _)
  have grid := theta_grid_small_constant_le L σPositive σCap detLower massL massDual jLe
  have gridForm : Real.exp ((51 / 100 : ℝ) * H * ((j : ℝ) / 2 * Real.log 2)) = A ^ ((51 / 100 : ℝ) * H) := by
    change _ = (((2 : ℝ) ^ ((j : ℝ) / 2)) ^ ((51 / 100 : ℝ) * H))
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have primal : theta L (s * A) 0 ≤ 20 * A ^ ((51 / 100 : ℝ) * H) :=
    ((theta_mono_width L (mul_pos sPositive aPositive) primalOrder).trans grid).trans_eq (by rw [gridForm])
  have dualWidth : X / B ≤ σ := (div_le_iff₀ bPositive).mpr (clipped.trans_eq (mul_comm _ _))
  have dual : theta (integralDual L) (X / B) 0 ≤ 2 :=
    (theta_mono_width (integralDual L) (div_pos xPositive bPositive) dualWidth).trans massDual
  have source := winding_mass_bound_eq_eleven L bPositive sPositive τ primitive
  have primalNonneg : 0 ≤ theta L (s * X) 0 := tsum_nonneg fun _ => Real.exp_nonneg _
  calc
    _ ≤ X ^ (-(Module.finrank ℝ E : ℤ)) * theta (integralDual L) (X / B) 0 * theta L (s * X) 0 :=
      source.1.trans source.2
    _ ≤ X ^ (-(Module.finrank ℝ E : ℤ)) * 2 * theta L (s * X) 0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dual (zpow_nonneg xPositive.le _))
        primalNonneg
    _ = (X ^ (-(Module.finrank ℝ E : ℤ)) * theta L (s * X) 0) * 2 := by ring
    _ ≤ (A ^ (-(Module.finrank ℝ E : ℤ)) * theta L (s * A) 0) * 2 :=
      mul_le_mul_of_nonneg_right (inverse_rank_mul_theta_antitone L sPositive aPositive aboveGrid)
        (by norm_num)
    _ ≤ (A ^ (-(Module.finrank ℝ E : ℤ)) * (20 * A ^ ((51 / 100 : ℝ) * H))) * 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left primal (zpow_nonneg aPositive.le _))
        (by norm_num)
    _ = _ := by
      rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
      change (A ^ (-H) * (20 * A ^ ((51 / 100 : ℝ) * H))) * 2 = _
      calc
        _ = 40 * (A ^ (-H) * A ^ ((51 / 100 : ℝ) * H)) := by ring
        _ = _ := by
          rw [← Real.rpow_add aPositive, show -H + (51 / 100 : ℝ) * H = -(49 / 100 : ℝ) * H by ring]

/-- The true finite dyadic sum for the sharp first outside window. -/
theorem sharp_first_outside_integral_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (rankLarge : 8192 ≤ Module.finrank ℝ E)
    {σ B s : ℝ} (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192) (bPositive : 0 < B)
    (sPositive : 0 < s) (sLe : s ≤ σ)
    (minUpper : ∀ τ ∈ outsideWindow B s, minimumX B s τ ≤ 1 / σ ^ 2)
    (detLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    (∫ τ in firstOutsideWindow B s σ, windingJointMass L B s τ / theta L B 0) ≤
      2880 * (s / B) * outsideDecay (Module.finrank ℝ E) := by
  let h := Module.finrank ℝ E
  let H := (h : ℝ)
  let u := outsideDecay h
  let f (τ : ℝ) := windingJointMass L B s τ / theta L B 0
  have intUnit := winding_ratio_integrable_unit L bPositive sPositive
  have part (n : ℕ) (hn : n ∈ firstLevels B σ) :
      (∫ τ in firstLevel B s σ n, f τ) ≤ (960 * (s / B)) * bandCost u n := by
    let A := bandLower n
    let Y := bandUpper n
    let S := firstLevel B s σ n
    let C := 40 * A ^ (-(49 / 100 : ℝ) * H)
    have constraints := (Finset.mem_filter.mp hn).2
    have aPositive : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
    have cNonnegative : 0 ≤ C := mul_nonneg (by norm_num) (Real.rpow_nonneg aPositive.le _)
    have YOne : 1 ≤ Y := one_le_pow₀ (by norm_num)
    have intoSmall := firstLevel_subset_smallX σPositive σCap bPositive sPositive minUpper n
    have subset : S ⊆ Icc (-(1 / 2) : ℝ) (1 / 2) := fun _ hτ => hτ.1.1.1
    have finite := measure_ne_top_of_subset subset unit_window_measure_ne_top
    have radiusSmall : Y * s / B < 1 := by
      have cap : σ ≤ 1 / 2 := σCap.trans (by norm_num)
      have square : σ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ σPositive.le cap 2
      calc
        _ ≤ (2 * (B * σ)) * s / B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right constraints.1 sPositive.le)
            bPositive.le
        _ = 2 * σ * s := by field_simp [bPositive.ne']
        _ ≤ 2 * σ ^ 2 := by
          simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left sLe
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) σPositive.le)
        _ < _ := by linarith only [square]
    have measureLe : volume.real S ≤ 6 * Y ^ 2 * s / B :=
      (measureReal_mono intoSmall (smallXWindow_ne_top B s Y)).trans
        (smallXWindow_real_measure_le bPositive sPositive YOne radiusSmall)
    have point (τ : ℝ) (ht : τ ∈ S) : f τ ≤ C := by
      have bounds := firstLevel_minimum_bounds σPositive σCap bPositive sPositive minUpper ht
      obtain ⟨a, b, primitive, exactScale⟩ := minimumX_attained_primitive bPositive sPositive τ
      exact sharp_clipped_band_ratio_le L σPositive σCap bPositive sPositive sLe
        detLower massL massDual constraints.2 primitive (bounds.1.trans_eq exactScale.symm)
        (exactScale.trans_le ht.1.2)
    calc
      _ ≤ ∫ _τ in S, C := setIntegral_mono_on (intUnit.mono_set subset)
        (integrableOn_const finite) (measurable_firstLevel bPositive sPositive n) point
      _ = volume.real S * C := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ (6 * Y ^ 2 * s / B) * C := mul_le_mul_of_nonneg_right measureLe cNonnegative
      _ = (s / B) * (240 * Y ^ 2 * A ^ (-(49 / 100 : ℝ) * H)) := by dsimp only [C]; ring
      _ ≤ (s / B) * (960 * bandCost u n) :=
        mul_le_mul_of_nonneg_left (dyadic_band_coefficient_le rankLarge n)
          (div_nonneg sPositive.le bPositive.le)
      _ = _ := by ring
  have integralPieces :
      (∫ τ in firstOutsideWindow B s σ, f τ) =
        ∑ n ∈ firstLevels B σ, ∫ τ in firstLevel B s σ n, f τ := by
    rw [firstOutside_eq_level_union σPositive σCap bPositive sPositive minUpper]
    apply integral_biUnion_finset
    · intro n _
      exact measurable_firstLevel bPositive sPositive n
    · intro n _ m _ hne
      exact firstLevel_disjoint B s σ hne
    · intro n _
      exact intUnit.mono_set (fun _ hτ => hτ.1.1.1)
  calc
    _ = ∑ n ∈ firstLevels B σ, ∫ τ in firstLevel B s σ n, f τ := integralPieces
    _ ≤ ∑ n ∈ firstLevels B σ, (960 * (s / B)) * bandCost u n := Finset.sum_le_sum part
    _ = (960 * (s / B)) * ∑ n ∈ firstLevels B σ, bandCost u n := by rw [Finset.mul_sum]
    _ ≤ (960 * (s / B)) * (3 * u) :=
      mul_le_mul_of_nonneg_left
        (bandCost_finset_sum_le (outsideDecay_nonneg h) (outsideDecay_le_half rankLarge) (firstLevels B σ))
        (mul_nonneg (by norm_num) (div_nonneg sPositive.le bPositive.le))
    _ = _ := by ring

/-- Literal first-range contribution meets 0.001/H, without any
dependence on β in the final decay. -/
theorem sharp_first_range_budget {h : ℕ} (rankLarge : 8192 ≤ h) :
    2880 * peelRadius (h : ℝ) * outsideDecay h ≤ (1 / 1000 : ℝ) / (h : ℝ) := by
  let H := (h : ℝ)
  have hLarge : (8192 : ℝ) ≤ H := by change (8192 : ℝ) ≤ (h : ℝ); exact_mod_cast rankLarge
  have hPos : 0 < H := by linarith
  have decay : outsideDecay h ≤ Real.exp (-(H / 10)) := by
    unfold outsideDecay
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have lower := mul_le_mul_of_nonneg_right log_two_bounds.1 hPos.le
    apply Real.exp_le_exp.mpr
    change Real.log 2 * (-H / 5) ≤ -(H / 10)
    linarith only [lower]
  have big : (2880 * 720 * (10 : ℝ) ^ 6) ≤ (1 / 1000 : ℝ) * H ^ 4 := by
    calc
      _ ≤ (1 / 1000 : ℝ) * (8192 : ℝ) ^ 4 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) hLarge _) (by norm_num)
  calc
    _ ≤ 2880 * H * (720 / (H / 10) ^ 6) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (peelRadius_le_rank hLarge) (by norm_num))
        (decay.trans (exp_neg_le_six (by positivity))) (outsideDecay_nonneg h) (by positivity)
    _ = (2880 * 720 * (10 : ℝ) ^ 6) / H ^ 5 := by field_simp [hPos.ne']
    _ ≤ ((1 / 1000 : ℝ) * H ^ 4) / H ^ 5 := div_le_div_of_nonneg_right big (by positivity)
    _ = _ := by change _ = (1 / 1000 : ℝ) / H; field_simp [hPos.ne']

/-- Direct actual normalized bound under the literal sharp scales. -/
theorem sharp_first_outside_normalized_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hLarge : 8192 ≤ Module.finrank ℝ E)
    {β σ B : ℝ} (βLe : β ≤ 1 / 10) (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (bPositive : 0 < B) (BUpper : B ≤ 200 * σ ^ (-1 - β))
    (detLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    let h := Module.finrank ℝ E
    let H := (h : ℝ)
    let s := nextRadius h σ
    (peelRadius H * (B / s)) *
      (∫ τ in firstOutsideWindow B s σ, windingJointMass L B s τ / theta L B 0) ≤
      (1 / 1000 : ℝ) / H := by
  intro h H s
  have sPositive : 0 < s := nextRadius_pos σPositive
  have sLe : s ≤ σ := nextRadius_le _ σPositive.le
  have gate := sharp_sqrt_gate hLarge σPositive σCap βLe BUpper
  have minUpper (τ : ℝ) (inside : τ ∈ outsideWindow B s) : minimumX B s τ ≤ 1 / σ ^ 2 :=
    ((minimumX_bounds_off_central bPositive sPositive inside.2 (abs_le.mpr inside.1)).2).trans gate
  have integral := sharp_first_outside_integral_le L hLarge σPositive σCap bPositive sPositive sLe
    minUpper detLower massL massDual
  have cancel : (B / s) * (s / B) = 1 := by field_simp [bPositive.ne', sPositive.ne']
  calc
    _ ≤ (peelRadius H * (B / s)) * (2880 * (s / B) * outsideDecay h) :=
      mul_le_mul_of_nonneg_left integral
        (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg bPositive.le sPositive.le))
    _ = 2880 * peelRadius H * outsideDecay h := by
      calc
        _ = ((B / s) * (s / B)) * (2880 * peelRadius H * outsideDecay h) := by ring
        _ = _ := by rw [cancel, one_mul]
    _ ≤ _ := sharp_first_range_budget hLarge

end KiwiLean.R189.SharpFirstIntegral
