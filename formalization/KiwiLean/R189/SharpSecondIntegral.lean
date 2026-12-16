import KiwiLean.R189.SharpSecondRange
import KiwiLean.R189.SharpPeelScales

/-!
# R189 small peels: integrate the actual second outside range

Use the previously proved genuine measurable minimum X. The sharp
scales give √(2B/s)≤σ⁻², validating the whole second range without
an assumed cutoff. Its measure is at most one. The growing B/s
prefactor is then absorbed into the explicit exponent
0.49 β H−2−β, with no lower bound on σ.
-/

noncomputable section

open MeasureTheory Module Set
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.WindingMassComparison KiwiLean.R189.WindingMinimumScale
open KiwiLean.R189.WindingOutsideScales KiwiLean.R189.WindingBandIntegral
open KiwiLean.R189.WindingContractionArithmetic KiwiLean.R189.SharpPeelScales
open KiwiLean.R189.SharpSecondRange

namespace KiwiLean.R189.SharpSecondIntegral

/-- Sharp width and next radius give the literal B/s power, uniformly for
arbitrarily small σ. -/
theorem sharp_width_ratio_le {h : ℕ} (hLarge : 8192 ≤ h)
    {σ β B : ℝ} (σPositive : 0 < σ) (BUpper : B ≤ 200 * σ ^ (-1 - β)) :
    B / nextRadius h σ ≤ 400 * σ ^ (-2 - β) := by
  let H := (h : ℝ)
  have large : (8192 : ℝ) ≤ H := by change (8192 : ℝ) ≤ (h : ℝ); exact_mod_cast hLarge
  have hPositive : 0 < H := by linarith
  let s := nextRadius h σ
  have sPositive : 0 < s := nextRadius_pos σPositive
  have quotient : 2 / H ≤ 1 / 2 := (div_le_iff₀ hPositive).mpr (by linarith)
  have expLower : (1 / 2 : ℝ) ≤ Real.exp (-(2 / H)) :=
    (by linarith only [quotient] : (1 / 2 : ℝ) ≤ -(2 / H) + 1).trans (Real.add_one_le_exp _)
  have sLower : σ / 2 ≤ s := by
    simpa only [s, nextRadius, div_eq_mul_inv, one_mul, H] using
      mul_le_mul_of_nonneg_left expLower σPositive.le
  calc
    _ ≤ (200 * σ ^ (-1 - β)) / s := div_le_div_of_nonneg_right BUpper sPositive.le
    _ ≤ (200 * σ ^ (-1 - β)) / (σ / 2) :=
      div_le_div_of_nonneg_left (by positivity) (half_pos σPositive) sLower
    _ = _ := by
      rw [show -2 - β = (-1 - β) - 1 by ring,
        Real.rpow_sub σPositive (-1 - β) 1, Real.rpow_one]
      rw [div_eq_mul_inv _ (σ / 2), inv_div]
      ring

/-- The attained minimum has the exact sharp admissible upper range. -/
theorem sharp_sqrt_gate {h : ℕ} (hLarge : 8192 ≤ h) {σ β B : ℝ}
    (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192) (βLe : β ≤ 1 / 10)
    (BUpper : B ≤ 200 * σ ^ (-1 - β)) :
    Real.sqrt (2 * B / nextRadius h σ) ≤ 1 / σ ^ 2 := by
  have σLeOne : σ ≤ 1 := σCap.trans (by norm_num)
  have reduction : σ ^ (-2 - β) ≤ σ ^ (-(3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge σPositive σLeOne (by linarith only [βLe])
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ = 2 * (B / nextRadius h σ) := by ring
    _ ≤ 2 * (400 * σ ^ (-2 - β)) :=
      mul_le_mul_of_nonneg_left (sharp_width_ratio_le hLarge σPositive BUpper) (by norm_num)
    _ ≤ 800 * σ ^ (-(3 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left reduction (by norm_num : (0 : ℝ) ≤ 800)
      linarith only [this]
    _ = (800 * σ) / σ ^ 4 := by
      rw [Real.rpow_neg σPositive.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      field_simp [σPositive.ne']
    _ ≤ 1 / σ ^ 4 := div_le_div_of_nonneg_right (by linarith only [σCap]) (by positivity)
    _ = _ := by ring

/-- Complement of small X within the actual outside window. -/
def secondOutsideWindow (B s σ : ℝ) : Set ℝ :=
  outsideWindow B s ∩ minimumX B s ⁻¹' Ioi (B * σ)

theorem measurable_secondOutsideWindow {B s σ : ℝ} (bPositive : 0 < B) (sPositive : 0 < s) :
    MeasurableSet (secondOutsideWindow B s σ) :=
  (measurable_outsideWindow B s).inter (measurable_minimumX bPositive sPositive measurableSet_Ioi)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Actual second-range integral with its exact normalized σ exponent. -/
theorem sharp_second_outside_normalized_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hLarge : 8192 ≤ Module.finrank ℝ E)
    {β σ B : ℝ} (βNonneg : 0 ≤ β) (βLe : β ≤ 1 / 10)
    (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (BLower : 4 * σ ^ (-1 - β) ≤ B) (BUpper : B ≤ 200 * σ ^ (-1 - β))
    (detLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    let H := (Module.finrank ℝ E : ℝ)
    let s := nextRadius (Module.finrank ℝ E) σ
    (peelRadius H * (B / s)) *
        (∫ τ in secondOutsideWindow B s σ, windingJointMass L B s τ / theta L B 0) ≤
      400 * peelRadius H * ((32 : ℝ) ^ H * σ ^ ((49 / 100 : ℝ) * β * H - 2 - β)) := by
  intro H s
  let window := secondOutsideWindow B s σ
  let C := (32 : ℝ) ^ H * σ ^ ((49 / 100 : ℝ) * β * H)
  have cNonnegative : 0 ≤ C := by positivity
  have bPositive : 0 < B :=
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos σPositive _)).trans_le BLower
  have sPositive : 0 < s := nextRadius_pos σPositive
  have sLe : s ≤ σ := nextRadius_le _ σPositive.le
  have upper := sharp_sqrt_gate hLarge σPositive σCap βLe BUpper
  have point (τ : ℝ) (ht : τ ∈ window) :
      windingJointMass L B s τ / theta L B 0 ≤ C := by
    obtain ⟨a, b, prim, minimum⟩ := minimumX_attained_primitive bPositive sPositive τ
    have minUpper :=
      (minimumX_bounds_off_central bPositive sPositive ht.1.2 (abs_le.mpr ht.1.1)).2
    exact sharp_second_range_ratio_le L hLarge βNonneg σPositive σCap BLower sPositive sLe
      detLower massL massDual prim (ht.2.trans_eq minimum.symm) (minimum.trans_le (minUpper.trans upper))
  have subset : window ⊆ Icc (-(1 / 2) : ℝ) (1 / 2) := fun _ h => h.1.1
  have finite := measure_ne_top_of_subset subset unit_window_measure_ne_top
  have integrable := (winding_ratio_integrable_unit L bPositive sPositive).mono_set subset
  have measureLe : volume.real window ≤ 1 :=
    (measureReal_mono subset unit_window_measure_ne_top).trans_eq unit_window_real_measure
  have integralLe : (∫ τ in window, windingJointMass L B s τ / theta L B 0) ≤ C := by
    calc
      _ ≤ ∫ _τ in window, C :=
        setIntegral_mono_on integrable (integrableOn_const finite)
          (measurable_secondOutsideWindow bPositive sPositive) point
      _ = volume.real window * C := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * C := mul_le_mul_of_nonneg_right measureLe cNonnegative
      _ = _ := one_mul _
  have rNonnegative : 0 ≤ peelRadius H := Real.sqrt_nonneg _
  change (peelRadius H * (B / s)) *
      (∫ τ in window, windingJointMass L B s τ / theta L B 0) ≤ _
  calc
    _ ≤ (peelRadius H * (B / s)) * C :=
      mul_le_mul_of_nonneg_left integralLe (mul_nonneg rNonnegative (div_nonneg bPositive.le sPositive.le))
    _ ≤ (peelRadius H * (400 * σ ^ (-2 - β))) * C :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sharp_width_ratio_le hLarge σPositive BUpper) rNonnegative)
        cNonnegative
    _ = _ := by
      dsimp only [C]
      calc
        _ = 400 * peelRadius H * ((32 : ℝ) ^ H *
            (σ ^ (-2 - β) * σ ^ ((49 / 100 : ℝ) * β * H))) := by ring
        _ = _ := by rw [← Real.rpow_add σPositive]; congr 3; ring

end KiwiLean.R189.SharpSecondIntegral
