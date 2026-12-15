module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import KiwiLean.R189.GaussianMoment

@[expose] public section

/-!
# R189: the small-width Gaussian estimate (5)

If θ_σ(L) ≤ 2, the terms at 0, v and -v force the width-σ
weight of each actual nonzero point to be at most 1/2. At a≤σ,
the weight is the old weight raised to (σ/a)². Pay one old
weight and bound the remaining power by a power of 1/2.
The nonzero mass at σ is at most one, and the zero term remains one.
-/

namespace KiwiLean.R189.SmallScaleGaussian

open KiwiLean.R189.GaussianMoment KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.LatticeWindings

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- Narrowing the width raises each individual Gaussian weight to the
square of the width ratio. -/
theorem gaussianWeight_rescale_pow (x : E) {a σ : ℝ}
    (aPositive : 0 < a) (σPositive : 0 < σ) :
    gaussianWeight a x = gaussianWeight σ x ^ ((σ / a) ^ 2) := by
  unfold gaussianWeight
  rw [← Real.exp_mul]
  congr 1
  field_simp [aPositive.ne', σPositive.ne']

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The vector and its negative are distinct and have equal weights.
Together with zero they exhaust at least 1 + 2·weight(v) of θ_σ(L). -/
theorem nonzero_gaussianWeight_le_half (L : Submodule ℤ E) [DiscreteTopology L]
    {σ : ℝ} (σPositive : 0 < σ) (massSmall : theta L σ 0 ≤ 2) (v : L) (nonzero : v ≠ 0) :
    gaussianWeight σ (v : E) ≤ 1 / 2 := by
  classical
  have realNonzero : (v : E) ≠ 0 := fun h => nonzero (Subtype.ext h)
  have oppositeDistinct : v ≠ -v := by
    intro same
    have equalOpposite : (v : E) = -(v : E) := by
      simpa only [Submodule.coe_neg] using congrArg (fun u : L => (u : E)) same
    have doubleZero : (2 : ℝ) • (v : E) = 0 := by
      rw [two_smul ℝ]
      calc
        _ = (v : E) + -(v : E) := congrArg ((v : E) + ·) equalOpposite
        _ = _ := add_neg_cancel _
    exact smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) realNonzero doubleZero
  have zeroSeparate : (0 : L) ∉ ({v, -v} : Finset L) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨nonzero.symm, (neg_ne_zero.mpr nonzero).symm⟩
  have triple :
      (∑ u ∈ ({0, v, -v} : Finset L), gaussianWeight σ (u : E)) ≤ theta L σ 0 := by
    calc
      _ ≤ ∑' u : L, gaussianWeight σ (u : E) :=
        (summable_gaussianWeight L σPositive).sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)
      _ = _ := (theta_eq_tsum_weight L σ).symm
  have zeroWeight : gaussianWeight σ ((0 : L) : E) = 1 := by simp [gaussianWeight]
  have oppositeWeight : gaussianWeight σ ((-v : L) : E) = gaussianWeight σ (v : E) := by
    simp only [Submodule.coe_neg, gaussianWeight, norm_neg]
  rw [Finset.sum_insert zeroSeparate, Finset.sum_pair oppositeDistinct, zeroWeight, oppositeWeight]
    at triple
  linarith only [triple, massSmall]

/-- The minimum length consequence stated immediately before (5). -/
theorem nonzero_norm_lower_at_small_mass (L : Submodule ℤ E) [DiscreteTopology L]
    {σ : ℝ} (σPositive : 0 < σ) (massSmall : theta L σ 0 ≤ 2) (v : L) (nonzero : v ≠ 0) :
    σ * Real.sqrt (Real.log 2 / Real.pi) ≤ ‖(v : E)‖ := by
  have half := nonzero_gaussianWeight_le_half L σPositive massSmall v nonzero
  have termPositive : 0 < gaussianWeight σ (v : E) := Real.exp_pos _
  have logs := Real.log_le_log termPositive half
  rw [gaussianWeight, Real.log_exp, Real.log_div (by norm_num : (1 : ℝ) ≠ 0)
    (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub] at logs
  have logBound : Real.log 2 ≤ Real.pi / σ ^ 2 * ‖(v : E)‖ ^ 2 := by
    linarith only [logs]
  have scaled : Real.log 2 * σ ^ 2 ≤ Real.pi * ‖(v : E)‖ ^ 2 := by
    calc
      _ ≤ (Real.pi / σ ^ 2 * ‖(v : E)‖ ^ 2) * σ ^ 2 :=
        mul_le_mul_of_nonneg_right logBound (sq_nonneg σ)
      _ = _ := by rw [mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ σPositive.ne')]
  have squareBound : (σ * Real.sqrt (Real.log 2 / Real.pi)) ^ 2 ≤ ‖(v : E)‖ ^ 2 := by
    calc
      _ = Real.log 2 * σ ^ 2 / Real.pi := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (Real.log_nonneg (by norm_num)) Real.pi_pos.le)]
        ring
      _ ≤ _ := (div_le_iff₀ Real.pi_pos).mpr (scaled.trans_eq (mul_comm _ _))
  exact (sq_le_sq₀ (mul_nonneg σPositive.le (Real.sqrt_nonneg _)) (norm_nonneg _)).mp squareBound

/-- The same series with the zero term replaced by zero. -/
private def offZeroWeight {L : Submodule ℤ E} (σ : ℝ) (v : L) : ℝ := by
  classical
  exact if v = 0 then 0 else gaussianWeight σ (v : E)

private theorem offZeroWeight_summable (L : Submodule ℤ E) [DiscreteTopology L]
    {σ : ℝ} (σPositive : 0 < σ) :
    Summable (offZeroWeight (L := L) σ) := by
  classical
  refine (summable_gaussianWeight L σPositive).of_nonneg_of_le ?_ ?_
  · intro v
    by_cases h : v = 0
    · simp only [offZeroWeight, ite_eq_left h, le_refl]
    · simpa only [offZeroWeight, ite_eq_right h, gaussianWeight] using
        (Real.exp_nonneg (-(Real.pi / σ ^ 2) * ‖(v : E)‖ ^ 2))
  · intro v
    by_cases h : v = 0
    · simpa only [offZeroWeight, ite_eq_left h, gaussianWeight] using
        (Real.exp_nonneg (-(Real.pi / σ ^ 2) * ‖(v : E)‖ ^ 2))
    · simp only [offZeroWeight, ite_eq_right h, le_refl]

private theorem offZeroWeight_sum (L : Submodule ℤ E) [DiscreteTopology L]
    {σ : ℝ} (σPositive : 0 < σ) :
    (∑' v : L, offZeroWeight σ v) = theta L σ 0 - 1 := by
  classical
  have zeroWeight : gaussianWeight σ ((0 : L) : E) = 1 := by simp [gaussianWeight]
  have split : theta L σ 0 = 1 + ∑' v : L, offZeroWeight σ v := by
    rw [theta_eq_tsum_weight L σ]
    simpa only [zeroWeight, offZeroWeight] using
      (summable_gaussianWeight L σPositive).tsum_eq_add_tsum_ite (0 : L)
  linarith only [split]

/-- R189 equation (5) for any genuine discrete integer lattice of
finite ambient dimension, including the L and integral-dual instances. -/
theorem theta_small_width_eq_five (L : Submodule ℤ E) [DiscreteTopology L]
    {a σ : ℝ} (aPositive : 0 < a) (aLe : a ≤ σ) (massSmall : theta L σ 0 ≤ 2) :
    theta L a 0 ≤ 1 + (2 : ℝ) ^ (1 - (σ / a) ^ 2) := by
  classical
  have σPositive : 0 < σ := aPositive.trans_le aLe
  let t := (σ / a) ^ 2
  have ratioOne : 1 ≤ σ / a := (le_div_iff₀ aPositive).mpr (by simpa using aLe)
  have exponentOne : 1 ≤ t := by
    dsimp only [t]
    nlinarith only [ratioOne, sq_nonneg (σ / a - 1)]
  let c := (2 : ℝ) ^ (1 - t)
  have cNonnegative : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have halfPower : ((1 / 2) : ℝ) ^ (t - 1) = c := by
    change _ = (2 : ℝ) ^ (1 - t)
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_sub]
  have compare (v : L) : offZeroWeight a v ≤ c * offZeroWeight σ v := by
    by_cases h : v = 0
    · simp only [offZeroWeight, ite_eq_left h, mul_zero, le_refl]
    · simp only [offZeroWeight, ite_eq_right h]
      let w := gaussianWeight σ (v : E)
      have wPositive : 0 < w := Real.exp_pos _
      calc
        _ = w ^ t := gaussianWeight_rescale_pow (v : E) aPositive σPositive
        _ = w ^ (1 + (t - 1)) := congrArg (fun z : ℝ => w ^ z) (by ring)
        _ = w * w ^ (t - 1) := by rw [Real.rpow_add wPositive, Real.rpow_one]
        _ ≤ w * ((1 / 2) : ℝ) ^ (t - 1) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow wPositive.le (nonzero_gaussianWeight_le_half L σPositive massSmall v h)
            (sub_nonneg.mpr exponentOne)) wPositive.le
        _ = _ := by rw [halfPower, mul_comm]
  have sumLe := (offZeroWeight_summable L aPositive).tsum_le_tsum compare
    ((offZeroWeight_summable L σPositive).mul_left c)
  rw [tsum_mul_left, offZeroWeight_sum L aPositive, offZeroWeight_sum L σPositive] at sumLe
  have σTail : theta L σ 0 - 1 ≤ 1 := by linarith only [massSmall]
  have aTail := sumLe.trans ((mul_le_mul_of_nonneg_left σTail cNonnegative).trans_eq (mul_one c))
  change theta L a 0 ≤ 1 + c
  linarith only [aTail]

end
end KiwiLean.R189.SmallScaleGaussian
