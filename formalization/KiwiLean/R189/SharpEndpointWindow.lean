import KiwiLean.R189.SharpScaleEnvelope
import KiwiLean.R189.BoundedRankStop

/-!
# R189 small peels: all endpoint lengths and reciprocals in one T-window

The actual two shell lengths have the profile bound from §2.3.
The bounded-rank stop uses the existing shortest-projection basis,
with the variable cutoff h₀ instead of the coarse fixed cutoff.
Its two Gaussian masses remain explicit. All bounds have the same
(T=C_{eta,h₀} n^{5/2+2eta}(log(n+2))^{(1+eta)/eta}).
-/

noncomputable section

open Module MeasureTheory
open KiwiLean.R189.SharpPeelScales KiwiLean.R189.SharpRadiusBudget
open KiwiLean.R189.SharpScaleEnvelope KiwiLean.R189.WindingShellCore
open KiwiLean.R189.WindingContractionArithmetic KiwiLean.R189.BoundedRankStop
open KiwiLean.R189.MatchedRankInduction KiwiLean.R189.MatchedProjection
open KiwiLean.R189.SmallScaleGaussian KiwiLean.R189.GaussianMoment KiwiLean.R189.LatticeGaussianPoisson

namespace KiwiLean.R189.SharpEndpointWindow

private def minimumCoefficient : ℝ := gaussianNormFloor 1

private theorem minimumCoefficient_pos : 0 < minimumCoefficient :=
  gaussianNormFloor_pos (by norm_num)

private theorem projectionFactor_pos : 0 < projectionFactor := by unfold projectionFactor; positivity

private theorem projectionFactor_le_one : projectionFactor ≤ 1 := by
  unfold projectionFactor
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by
    rw [one_mul]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)

/-- One constant covers both the two shell norms and the two
reciprocal bounded-rank stopping directions. -/
def sharpWindowConstant (β : ℝ) (h₀ : ℕ) : ℝ :=
  max (256 * radiusCoefficient β ^ (-1 - β))
    (max (((h₀ : ℝ) + 1) / minimumCoefficient * (radiusCoefficient β)⁻¹)
      ((projectionFactor ^ h₀ * minimumCoefficient)⁻¹ * (radiusCoefficient β)⁻¹))

/-- The literal common profile specified in §2.3. -/
def sharpWindowT (β : ℝ) (n h₀ : ℕ) : ℝ := sharpWindowConstant β h₀ * sharpProfile β n

theorem sharpWindowConstant_pos (β : ℝ) (h₀ : ℕ) : 0 < sharpWindowConstant β h₀ := by
  unfold sharpWindowConstant
  exact (mul_pos (by norm_num) (Real.rpow_pos_of_pos (radiusCoefficient_pos β) _)).trans_le (le_max_left _ _)

theorem sharpWindowT_pos {β : ℝ} (βPositive : 0 < β) {n : ℕ} (nPositive : 0 < n) (h₀ : ℕ) :
    0 < sharpWindowT β n h₀ :=
  mul_pos (sharpWindowConstant_pos β h₀) (zero_lt_one.trans_le (sharpProfile_one_le βPositive nPositive))

/-- Bounds on the two actual endpoint lengths a_v and 1/a_w.
Both shell hypotheses come from the sharp probabilistic lemma, not
from an assertion that either sample is at the exact center. -/
theorem sharp_pair_endpoints_in_window {β σ a b D : ℝ} {h n h₀ : ℕ} (βPositive : 0 < β)
    (rank : 4 ≤ h) (rankBudget : h ≤ n) (allowed : SharpEligible β n h σ)
    (Dlo : 1 / 2 ≤ D) (Dhi : D ≤ 2)
    (aLo : shellRadius h (sharpFirstWidth β σ) / 2 ≤ a)
    (aHi : a ≤ 2 * shellRadius h (sharpFirstWidth β σ))
    (bLo : a / (2 * D) ≤ b) (bHi : b ≤ 2 * a / D) :
    (1 / sharpWindowT β n h₀ ≤ a ∧ a ≤ sharpWindowT β n h₀) ∧
    (1 / sharpWindowT β n h₀ ≤ 1 / b ∧ 1 / b ≤ sharpWindowT β n h₀) := by
  let T := sharpWindowT β n h₀
  have nPositive : 0 < n := by omega
  have hFour : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast rank
  have DPositive : 0 < D := by linarith only [Dlo]
  have nRealPositive : 0 < (n : ℝ) := by exact_mod_cast nPositive
  have σPositive : 0 < σ :=
    (div_pos (mul_pos (Real.exp_pos _) (sharpStart_pos β n)) (pow_pos nRealPositive 2)).trans_le
      (sharpEligible_uniform_lower nPositive allowed)
  have σLe : σ ≤ 1 := ((sharpEligible_le_start allowed).trans (min_le_left _ _)).trans (by norm_num)
  have BPositive := sharpFirstWidth_pos β σPositive
  have basePower : 1 ≤ σ ^ (-1 - β) :=
    (Real.one_rpow _).symm.trans_le
      (Real.rpow_le_rpow_of_nonpos σPositive σLe (by linarith only [βPositive]))
  have BLower : 32 ≤ sharpFirstWidth β σ := by unfold sharpFirstWidth; linarith only [basePower]
  have rLower : 1 / 2 ≤ peelRadius (h : ℝ) := by
    unfold peelRadius
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
    nlinarith only [hFour, Real.pi_lt_four]
  have gLower : 16 ≤ shellRadius h (sharpFirstWidth β σ) := by
    unfold shellRadius
    have scaled := mul_le_mul BLower rLower (by norm_num : (0 : ℝ) ≤ 1 / 2) BPositive.le
    linarith only [scaled]
  have aEight : 8 ≤ a := by linarith only [aLo, gLower]
  have rUpper : peelRadius (h : ℝ) ≤ Real.sqrt (h : ℝ) := by
    unfold peelRadius
    apply Real.sqrt_le_sqrt
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
    have denominator : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left denominator (Nat.cast_nonneg h)
  have gUpper : shellRadius h (sharpFirstWidth β σ) ≤ 32 * (Real.sqrt (h : ℝ) * σ ^ (-1 - β)) := by
    calc
      _ ≤ sharpFirstWidth β σ * Real.sqrt (h : ℝ) := mul_le_mul_of_nonneg_left rUpper BPositive.le
      _ = _ := by unfold sharpFirstWidth; ring
  have peelBudget := sharpEligible_peel_scale_le βPositive nPositive rankBudget allowed
  have constantLe : 256 * radiusCoefficient β ^ (-1 - β) ≤ sharpWindowConstant β h₀ := le_max_left _ _
  have aBound : a ≤ 64 * (Real.sqrt (h : ℝ) * σ ^ (-1 - β)) := by linarith only [aHi, gUpper]
  have bBound : b ≤ 4 * a := by
    have quotientLe : 2 * a / D ≤ 4 * a := (div_le_iff₀ DPositive).mpr (by
      have p := mul_le_mul_of_nonneg_left Dlo (show 0 ≤ 4 * a by linarith only [aEight])
      linarith only [p])
    exact bHi.trans quotientLe
  have bOne : 1 ≤ b := ((le_div_iff₀ (by positivity : 0 < 2 * D)).mpr
    (by linarith only [aEight, Dhi])).trans bLo
  have aOne : 1 ≤ a := by linarith only [aEight]
  have mainBound : 256 * (Real.sqrt (h : ℝ) * σ ^ (-1 - β)) ≤ T := by
    calc
      _ ≤ 256 * (radiusCoefficient β ^ (-1 - β) * sharpProfile β n) :=
        mul_le_mul_of_nonneg_left peelBudget (by norm_num)
      _ = (256 * radiusCoefficient β ^ (-1 - β)) * sharpProfile β n := by ring
      _ ≤ T := mul_le_mul_of_nonneg_right constantLe (zero_le_one.trans (sharpProfile_one_le βPositive nPositive))
  have aUpper : a ≤ T := by
    have nonnegative : 0 ≤ Real.sqrt (h : ℝ) * σ ^ (-1 - β) := by positivity
    linarith only [aBound, mainBound, nonnegative]
  have bUpper : b ≤ T := by linarith only [bBound, aBound, mainBound]
  have TOne : 1 ≤ T := aOne.trans aUpper
  have bPositive : 0 < b := zero_lt_one.trans_le bOne
  refine ⟨⟨?_, aUpper⟩, ⟨?_, ?_⟩⟩
  · exact ((one_div_le_one_div_of_le zero_lt_one TOne).trans_eq (one_div_one)).trans aOne
  · exact one_div_le_one_div_of_le bPositive bUpper
  · exact ((one_div_le_one_div_of_le zero_lt_one bOne).trans_eq (one_div_one)).trans TOne

/-- The actual bounded-rank stopping basis with an arbitrary h₀.
Its geometric proof is reused from BoundedRankStop. -/
theorem exists_sharp_stop_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {σ : ℝ} {h₀ : ℕ}
    (σPositive : 0 < σ) (small : finrank ℝ E ≤ h₀ + 1)
    (mass : theta L σ 0 ≤ 2) (dual : theta (integralDual L) σ 0 ≤ 2) :
    HasBoundedGSBasis L (projectionFactor ^ h₀ * gaussianNormFloor σ)
      (((h₀ : ℝ) + 1) / gaussianNormFloor σ) := by
  let := integralDual_discrete L
  have floorPos := gaussianNormFloor_pos σPositive
  obtain ⟨k, b, bounds⟩ := exists_bounded_basis_of_norm_floors L floorPos.le floorPos
    (fun x nonzero => nonzero_norm_lower_at_small_mass L σPositive mass x nonzero)
    (fun y nonzero => nonzero_norm_lower_at_small_mass (integralDual L) σPositive dual y nonzero)
  have exponentLe : finrank ℝ E - 1 ≤ h₀ := by omega
  have lower : projectionFactor ^ h₀ ≤ projectionFactor ^ (finrank ℝ E - 1) := by
    rw [show h₀ = (finrank ℝ E - 1) + (h₀ - (finrank ℝ E - 1)) by omega, pow_add]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_one₀ projectionFactor_pos.le projectionFactor_le_one)
      (pow_nonneg projectionFactor_pos.le _)).trans_eq (mul_one _)
  have rankLe : (finrank ℝ E : ℝ) ≤ (h₀ : ℝ) + 1 := by exact_mod_cast small
  exact ⟨k, b, fun i => ⟨(mul_le_mul_of_nonneg_right lower floorPos.le).trans (bounds i).1,
    (bounds i).2.trans ((div_le_div_iff_of_pos_right floorPos).mpr rankLe)⟩⟩

/-- At a sharp eligible stop, the actual basis fits [1/T,T] for
the very same T as the two half-peel endpoints. -/
theorem exists_sharp_stop_basis_in_window {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {β σ : ℝ} {n h₀ : ℕ} (βPositive : 0 < β) (nPositive : 0 < n)
    (σPositive : 0 < σ) (small : finrank ℝ E ≤ h₀ + 1)
    (allowed : SharpEligible β n (finrank ℝ E) σ)
    (mass : theta L σ 0 ≤ 2) (dual : theta (integralDual L) σ 0 ≤ 2) :
    HasBoundedGSBasis L (1 / sharpWindowT β n h₀) (sharpWindowT β n h₀) := by
  let c := minimumCoefficient
  let lower := projectionFactor ^ h₀ * gaussianNormFloor σ
  let upper := ((h₀ : ℝ) + 1) / gaussianNormFloor σ
  let T := sharpWindowT β n h₀
  have cPositive : 0 < c := minimumCoefficient_pos
  have floorEq : gaussianNormFloor σ = σ * c := by
    change σ * Real.sqrt (Real.log 2 / Real.pi) = σ * (1 * Real.sqrt (Real.log 2 / Real.pi))
    rw [one_mul]
  have floorPositive := gaussianNormFloor_pos σPositive
  have lowerPositive : 0 < lower := mul_pos (pow_pos projectionFactor_pos _) floorPositive
  have reciprocal := sharpEligible_inverse_scale_le βPositive nPositive allowed
  have profileNonneg := (zero_le_one.trans (sharpProfile_one_le βPositive nPositive))
  have inverseLower : lower⁻¹ ≤ T := by
    have basePositive : 0 < projectionFactor ^ h₀ * c := mul_pos (pow_pos projectionFactor_pos _) cPositive
    calc
      _ = (projectionFactor ^ h₀ * c)⁻¹ * σ⁻¹ := by
        unfold lower
        rw [floorEq, show projectionFactor ^ h₀ * (σ * c) = σ * (projectionFactor ^ h₀ * c) by ring,
          mul_inv_rev]
      _ ≤ (projectionFactor ^ h₀ * c)⁻¹ * ((radiusCoefficient β)⁻¹ * sharpProfile β n) :=
        mul_le_mul_of_nonneg_left reciprocal (inv_nonneg.mpr basePositive.le)
      _ = ((projectionFactor ^ h₀ * c)⁻¹ * (radiusCoefficient β)⁻¹) * sharpProfile β n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) profileNonneg
  have upperBound : upper ≤ T := by
    have leadNonneg : 0 ≤ ((h₀ : ℝ) + 1) / c := div_nonneg (by positivity) cPositive.le
    calc
      _ = (((h₀ : ℝ) + 1) / c) * σ⁻¹ := by
        unfold upper
        rw [floorEq, div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv, mul_assoc]
      _ ≤ (((h₀ : ℝ) + 1) / c) * ((radiusCoefficient β)⁻¹ * sharpProfile β n) :=
        mul_le_mul_of_nonneg_left reciprocal leadNonneg
      _ = ((((h₀ : ℝ) + 1) / c) * (radiusCoefficient β)⁻¹) * sharpProfile β n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) profileNonneg
  have lowerBound : 1 / T ≤ lower :=
    (one_div_le_one_div_of_le (inv_pos.mpr lowerPositive) inverseLower).trans_eq
      (by rw [one_div, inv_inv])
  obtain ⟨k, b, bounds⟩ := exists_sharp_stop_basis L σPositive small mass dual
  exact ⟨k, b, fun i => ⟨lowerBound.trans (bounds i).1, (bounds i).2.trans upperBound⟩⟩

end KiwiLean.R189.SharpEndpointWindow
