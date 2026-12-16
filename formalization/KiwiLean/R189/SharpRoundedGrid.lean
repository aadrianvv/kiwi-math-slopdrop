import KiwiLean.R189.SharpPairedGrid

/-!
# R189 small peels: round to the genuine dyadic Gaussian grid

For 1≤Y≤σ⁻², round upward to the least grid point with width at
least Y. The ratio is at most √2, not 2. The literal two exponent
estimates yield a concrete choice C=4 in SMALL-PEELS.md:132–135;
this does not throw away p₊+q−H.
-/

noncomputable section

open MeasureTheory Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.IntermediateScaleGaussian
open KiwiLean.R189.SharpDyadicGrid KiwiLean.R189.SharpPairedGrid

namespace KiwiLean.R189.SharpRoundedGrid

/-- Rounded-up multiplier 2^(j/2), with the exact finite cutoff. -/
theorem exists_rounded_grid {σ Y : ℝ} (σPositive : 0 < σ) (yOne : 1 ≤ Y)
    (yUpper : Y ≤ 1 / σ ^ 2) :
    ∃ j : ℕ, j ≤ scaleCount σ ∧
      Y ≤ (2 : ℝ) ^ ((j : ℝ) / 2) ∧ (2 : ℝ) ^ ((j : ℝ) / 2) ≤ Real.sqrt 2 * Y := by
  let t := 2 * Real.log Y / Real.log 2
  let j := Nat.ceil t
  let Z := (2 : ℝ) ^ ((j : ℝ) / 2)
  have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have yPos : 0 < Y := zero_lt_one.trans_le yOne
  have zPos : 0 < Z := Real.rpow_pos_of_pos (by norm_num) _
  have sqrtPos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have tNonneg : 0 ≤ t := div_nonneg
    (mul_nonneg (by norm_num) (Real.log_nonneg yOne)) logTwoPos.le
  have tIdentity : t * Real.log 2 = 2 * Real.log Y :=
    div_mul_cancel₀ _ logTwoPos.ne'
  have logUpper : Real.log Y ≤ -2 * Real.log σ := by
    have r := Real.log_le_log yPos yUpper
    rw [Real.log_div one_ne_zero (pow_ne_zero _ σPositive.ne'), Real.log_one, Real.log_pow] at r
    norm_num at r
    linarith only [r]
  have tUpper : t ≤ 4 * gridLog σ := by
    apply (mul_le_mul_iff_left₀ logTwoPos).mp
    rw [tIdentity, mul_assoc, gridLog_mul_log_two]
    linarith only [logUpper]
  have jLower : t ≤ (j : ℝ) := Nat.le_ceil t
  have jUpper : (j : ℝ) < t + 1 := Nat.ceil_lt_add_one tNonneg
  refine ⟨j, Nat.ceil_mono tUpper, ?_, ?_⟩
  · apply (Real.log_le_log_iff yPos zPos).mp
    change Real.log Y ≤ Real.log ((2 : ℝ) ^ ((j : ℝ) / 2))
    rw [Real.log_rpow (by norm_num)]
    have scaled := mul_le_mul_of_nonneg_right jLower logTwoPos.le
    rw [tIdentity] at scaled
    linarith only [scaled]
  · apply (Real.log_le_log_iff zPos (mul_pos sqrtPos yPos)).mp
    change Real.log ((2 : ℝ) ^ ((j : ℝ) / 2)) ≤ Real.log (Real.sqrt 2 * Y)
    rw [Real.log_mul sqrtPos.ne' yPos.ne', Real.sqrt_eq_rpow, Real.log_rpow (by norm_num),
      Real.log_rpow (by norm_num)]
    have scaled := mul_le_mul_of_nonneg_right jUpper.le logTwoPos.le
    rw [add_mul, tIdentity, one_mul] at scaled
    linarith only [scaled]

/-- The exact rounding charge is bounded by one universal exponential
factor, with the original multiplier still raised to the same exponent. -/
theorem rounded_rpow_budget {H a Y Z : ℝ} (hOne : 1 ≤ H) (aNonnegative : 0 ≤ a)
    (aUpper : a ≤ H + 1) (yNonnegative : 0 ≤ Y) (yz : Y ≤ Z)
    (zUpper : Z ≤ Real.sqrt 2 * Y) : 2 * Z ^ a ≤ (4 : ℝ) ^ H * Y ^ a := by
  have sqrtNonnegative : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have roundCost : Real.sqrt 2 ^ a ≤ (2 : ℝ) ^ H := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [aUpper, hOne])
  have twoLe : 2 ≤ (2 : ℝ) ^ H := by
    calc
      _ = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hOne
  have coefficient : 2 * (2 : ℝ) ^ H ≤ (4 : ℝ) ^ H := by
    calc
      _ ≤ (2 : ℝ) ^ H * (2 : ℝ) ^ H :=
        mul_le_mul_of_nonneg_right twoLe (Real.rpow_nonneg (by norm_num) _)
      _ = _ := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
  calc
    _ ≤ 2 * (Real.sqrt 2 * Y) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (yNonnegative.trans yz) zUpper aNonnegative)
        (by norm_num)
    _ = (2 * Real.sqrt 2 ^ a) * Y ^ a := by rw [Real.mul_rpow sqrtNonnegative yNonnegative, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left roundCost (by norm_num : (0 : ℝ) ≤ 2)).trans coefficient)
      (Real.rpow_nonneg yNonnegative _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Actual non-grid mass bounds, with the literal p₊ and q and a
universal rounding coefficient C=4. -/
theorem theta_paired_rounded_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hLarge : 8192 ≤ Module.finrank ℝ E)
    {σ Y : ℝ} (σPositive : 0 < σ) (σCap : σ ≤ 1 / 8192)
    (detLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2)
    (yOne : 1 ≤ Y) (yUpper : Y ≤ 1 / σ ^ 2) :
    let H := Module.finrank ℝ E
    let D := ZLattice.covolume L
    theta L (σ * Y) 0 ≤ (4 : ℝ) ^ (H : ℝ) * Y ^ max (gridExponent H σ D) 0 ∧
      theta (integralDual L) (σ * Y) 0 ≤ (4 : ℝ) ^ (H : ℝ) * Y ^ dualGridExponent H σ D := by
  intro H D
  let p := gridExponent H σ D
  let q := dualGridExponent H σ D
  let : DiscreteTopology (integralDual L) := integralDual_discrete L
  have hOne : 1 ≤ (H : ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℝ E from (by norm_num : 1 ≤ 8192).trans hLarge)
  have yNonnegative : 0 ≤ Y := zero_le_one.trans yOne
  have yPositive : 0 < Y := zero_lt_one.trans_le yOne
  obtain ⟨j, jLe, yz, ZLe⟩ := exists_rounded_grid σPositive yOne yUpper
  let Z := (2 : ℝ) ^ ((j : ℝ) / 2)
  have zOne : 1 ≤ Z := yOne.trans yz
  have masses := theta_paired_grid_le L σPositive σCap massL massDual jLe
  have budgets := lattice_exponent_bounds L hLarge σPositive σCap detLower massDual
  have qNonneg : 0 ≤ q := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 100)
    (Nat.cast_nonneg H)).trans budgets.qLower
  have widthLe : σ * Y ≤ dyadicWidth σ j := by
    unfold dyadicWidth
    rw [mul_comm _ σ]
    exact mul_le_mul_of_nonneg_left yz σPositive.le
  constructor
  · calc
      _ ≤ theta L (dyadicWidth σ j) 0 := theta_mono_width L (mul_pos σPositive yPositive) widthLe
      _ ≤ 2 * Z ^ p := masses.1
      _ ≤ 2 * Z ^ max p 0 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le zOne (le_max_left _ _)) (by norm_num)
      _ ≤ _ := rounded_rpow_budget hOne (le_max_right _ _) budgets.pUpper yNonnegative yz ZLe
  · calc
      _ ≤ theta (integralDual L) (dyadicWidth σ j) 0 :=
        theta_mono_width (integralDual L) (mul_pos σPositive yPositive) widthLe
      _ ≤ 2 * Z ^ q := masses.2
      _ ≤ _ := rounded_rpow_budget hOne qNonneg budgets.qUpper yNonnegative yz ZLe

end KiwiLean.R189.SharpRoundedGrid
