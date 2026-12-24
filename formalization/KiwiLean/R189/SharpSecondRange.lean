import KiwiLean.R189.SharpRoundedGrid

/-!
# R189 small peels: actual second-range winding majorant

For a primitive pair with Bσ < X ≤ σ⁻², the two rounded grid
estimates apply to X and X/(Bσ). The exponent sum costs at most
2^((H+2)/2), while the dual factor pays σ^(0.49 β H).
This is SMALL-PEELS.md (178)–(181), with a concrete C₁=32.

No statement is made here about which pair minimizes X, the measure
of its region, or the first outside range.
-/

noncomputable section

open Module MeasureTheory
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.WindingMassComparison
open KiwiLean.R189.IntermediateScaleGaussian KiwiLean.R189.SharpDyadicGrid
open KiwiLean.R189.SharpPairedGrid KiwiLean.R189.SharpRoundedGrid

namespace KiwiLean.R189.SharpSecondRange

/-- Literal lower width gives Bσ≥4σ^(-β), before any rank estimate. -/
theorem sharp_width_product_lower {β σ B : ℝ} (σPositive : 0 < σ)
    (BLower : 4 * σ ^ (-1 - β) ≤ B) : 4 * σ ^ (-β) ≤ B * σ := by
  calc
    _ = (4 * σ ^ (-1 - β)) * σ := by
      rw [show -1 - β = -1 + -β by ring, Real.rpow_add σPositive, Real.rpow_neg_one]
      field_simp [σPositive.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right BLower σPositive.le

/-- Loss from the small positive defect in p₊+q−H. -/
theorem middle_power_le {h : ℕ} {σ X w : ℝ} (σPositive : 0 < σ)
    (σCap : σ ≤ 1 / 8192) (xOne : 1 ≤ X) (xUpper : X ≤ 1 / σ ^ 2)
    (defect : w ≤ ((h : ℝ) + 2) / (scaleCount σ : ℝ)) :
    X ^ w ≤ (2 : ℝ) ^ (((h : ℝ) + 2) / 2) := by
  let M := (scaleCount σ : ℝ)
  let H := (h : ℝ)
  have xPos : 0 < X := zero_lt_one.trans_le xOne
  have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have count := grid_count_bounds σPositive σCap
  have mPositive : 0 < M := by
    change (0 : ℝ) < (scaleCount σ : ℝ)
    linarith only [count.1, count.2.1]
  have logBound : Real.log X ≤ M / 2 * Real.log 2 := by
    have raw := Real.log_le_log xPos xUpper
    rw [Real.log_div one_ne_zero (pow_ne_zero _ σPositive.ne'), Real.log_one, Real.log_pow] at raw
    norm_num at raw
    have scale := mul_le_mul_of_nonneg_right count.2.1 logTwoPos.le
    rw [mul_assoc, gridLog_mul_log_two] at scale
    change Real.log X ≤ (scaleCount σ : ℝ) / 2 * Real.log 2
    linarith only [raw, scale]
  have baseBound : X ≤ (2 : ℝ) ^ (M / 2) := by
    apply (Real.log_le_log_iff xPos (Real.rpow_pos_of_pos (by norm_num) _)).mp
    rw [Real.log_rpow (by norm_num)]
    exact logBound
  have rNonneg : 0 ≤ (H + 2) / M := div_nonneg (by positivity) mPositive.le
  calc
    _ ≤ X ^ ((H + 2) / M) := Real.rpow_le_rpow_of_exponent_le xOne defect
    _ ≤ ((2 : ℝ) ^ (M / 2)) ^ ((H + 2) / M) :=
      Real.rpow_le_rpow xPos.le baseBound rNonneg
    _ = _ := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      change M / 2 * ((H + 2) / M) = (H + 2) / 2
      field_simp [mPositive.ne']

/-- The literal two mass bounds applied to the real E(τ)/Z in the
second range. The exact same primitive pair supplies X in both factors. -/
theorem sharp_second_range_ratio_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hLarge : 8192 ≤ Module.finrank ℝ E)
    {β σ B s τ : ℝ} (βNonneg : 0 ≤ β) (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (BLower : 4 * σ ^ (-1 - β) ≤ B) (sPositive : 0 < s) (sLe : s ≤ σ)
    (detLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2)
    {a b : ℤ} (primitive : IsCoprime a b)
    (xAbove : B * σ < windingScale B s τ a b)
    (xBelow : windingScale B s τ a b ≤ 1 / σ ^ 2) :
    windingJointMass L B s τ / theta L B 0 ≤
      (32 : ℝ) ^ (Module.finrank ℝ E : ℝ) *
        σ ^ ((49 / 100 : ℝ) * β * (Module.finrank ℝ E : ℝ)) := by
  let h := Module.finrank ℝ E
  let H := (h : ℝ)
  let D := ZLattice.covolume L
  let p := max (gridExponent h σ D) 0
  let q := dualGridExponent h σ D
  let X := windingScale B s τ a b
  let Y := X / (B * σ)
  have hRealLarge : (8192 : ℝ) ≤ H := by
    change (8192 : ℝ) ≤ (Module.finrank ℝ E : ℝ)
    exact_mod_cast hLarge
  have hNonneg : 0 ≤ H := Nat.cast_nonneg _
  have σLeOne : σ ≤ 1 := σCap.trans (by norm_num)
  have bPositive : 0 < B :=
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos σPositive _)).trans_le BLower
  have productPositive := mul_pos bPositive σPositive
  have σLowerOne : 1 ≤ σ ^ (-β) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos σPositive σLeOne (neg_nonpos.mpr βNonneg)
  have productUpperPower : σ ^ (-β) ≤ B * σ :=
    (le_mul_of_one_le_left (Real.rpow_nonneg σPositive.le _) (by norm_num)).trans
      (sharp_width_product_lower σPositive BLower)
  have productOne := σLowerOne.trans productUpperPower
  have xPositive : 0 < X := productPositive.trans xAbove
  have xOne : 1 ≤ X := productOne.trans xAbove.le
  have yOne : 1 ≤ Y := (le_div_iff₀ productPositive).mpr (by simpa only [one_mul] using xAbove.le)
  have yBelow : Y ≤ 1 / σ ^ 2 := (div_le_self xPositive.le productOne).trans xBelow
  have massPrimal := (theta_paired_rounded_le L hLarge σPositive σCap detLower massL massDual xOne xBelow).1
  have massSecond := (theta_paired_rounded_le L hLarge σPositive σCap detLower massL massDual yOne yBelow).2
  let : DiscreteTopology (integralDual L) := integralDual_discrete L
  have primal : theta L (s * X) 0 ≤ (4 : ℝ) ^ H * X ^ p :=
    (theta_mono_width L (mul_pos sPositive xPositive)
      (mul_le_mul_of_nonneg_right sLe xPositive.le)).trans massPrimal
  have dualWidth : σ * Y = X / B := by
    dsimp only [Y]
    field_simp [σPositive.ne', bPositive.ne']
  have dual : theta (integralDual L) (X / B) 0 ≤ (4 : ℝ) ^ H * Y ^ q := by
    rwa [dualWidth] at massSecond
  have exponent := lattice_exponent_bounds L hLarge σPositive σCap detLower massDual
  have middle : X ^ (p + q - H) ≤ (2 : ℝ) ^ ((H + 2) / 2) :=
    middle_power_le σPositive σCap xOne xBelow exponent.pairBudget
  have qNonnegative : 0 ≤ q := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 100) hNonneg).trans
    exponent.qLower
  have dualDecay : (B * σ) ^ (-q) ≤ σ ^ ((49 / 100 : ℝ) * β * H) := by
    calc
      _ ≤ (σ ^ (-β)) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos σPositive _) productUpperPower
          (neg_nonpos.mpr qNonnegative)
      _ = σ ^ ((-β) * (-q)) := (Real.rpow_mul σPositive.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge σPositive σLeOne
        (by nlinarith only [mul_le_mul_of_nonneg_left exponent.qLower βNonneg])
  have factor :
      X ^ (-H) * ((4 : ℝ) ^ H * Y ^ q) * ((4 : ℝ) ^ H * X ^ p) =
        (16 : ℝ) ^ H * X ^ (p + q - H) * (B * σ) ^ (-q) := by
    calc
      _ = ((4 : ℝ) ^ H * (4 : ℝ) ^ H) * (X ^ (-H) * X ^ p * X ^ q) * (B * σ) ^ (-q) := by
        dsimp only [Y]
        rw [Real.div_rpow xPositive.le productPositive.le, div_eq_mul_inv,
          ← Real.rpow_neg productPositive.le]
        ring
      _ = _ := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 4),
          ← Real.rpow_add xPositive, ← Real.rpow_add xPositive,
          show -H + p + q = p + q - H by ring]
        norm_num
  have coefficient : (16 : ℝ) ^ H * (2 : ℝ) ^ ((H + 2) / 2) ≤ (32 : ℝ) ^ H := by
    calc
      _ ≤ (16 : ℝ) ^ H * (2 : ℝ) ^ H :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
          (Real.rpow_nonneg (by norm_num) _)
      _ = _ := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
  have comparison := winding_mass_bound_eq_eleven L bPositive sPositive τ primitive
  have primalNonnegative : 0 ≤ theta L (s * X) 0 := tsum_nonneg fun _ => Real.exp_nonneg _
  calc
    _ ≤ X ^ (-(h : ℤ)) * theta (integralDual L) (X / B) 0 * theta L (s * X) 0 :=
      comparison.1.trans comparison.2
    _ = X ^ (-H) * theta (integralDual L) (X / B) 0 * theta L (s * X) 0 := by
      rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    _ ≤ X ^ (-H) * ((4 : ℝ) ^ H * Y ^ q) * ((4 : ℝ) ^ H * X ^ p) :=
      mul_le_mul (mul_le_mul_of_nonneg_left dual (Real.rpow_nonneg xPositive.le _)) primal
        primalNonnegative (mul_nonneg (Real.rpow_nonneg xPositive.le _) (by positivity))
    _ = _ := factor
    _ ≤ ((16 : ℝ) ^ H * (2 : ℝ) ^ ((H + 2) / 2)) * σ ^ ((49 / 100 : ℝ) * β * H) :=
      mul_le_mul (mul_le_mul_of_nonneg_left middle (Real.rpow_nonneg (by norm_num) _))
        dualDecay (Real.rpow_nonneg productPositive.le _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right coefficient (Real.rpow_nonneg σPositive.le _)

end KiwiLean.R189.SharpSecondRange
