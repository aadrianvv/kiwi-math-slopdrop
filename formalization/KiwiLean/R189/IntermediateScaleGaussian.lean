module

public import Mathlib.Algebra.Order.Floor.Semiring
public import KiwiLean.R189.GaussianMoment
public import KiwiLean.R189.GaussianLogConvexity

@[expose] public section

/-!
# R189: the intermediate-width estimate (6)

Equation (3) makes the first differences of log θ along the √2-grid
nondecreasing. The chord bound compares every intermediate term to
the first and last ones. At the last width we use Poisson and the
dual mass bound; the exact ceiling M controls the small loss in slope.

The explicit condition h≥8192 witnesses the source's sufficiently
large h. The estimate at 0≤j≤M keeps the source's constant 20 and
exponent 0.51h, with no assumption about the subsequent peeling.
-/

namespace KiwiLean.R189.IntermediateScaleGaussian

open MeasureTheory Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.GaussianLogConvexity

noncomputable section

/-- A sequence with nondecreasing first differences lies below its
endpoint chord. The formulation also covers M=0 without division. -/
theorem convex_nat_sequence_chord (f : ℕ → ℝ)
    (convexStep : ∀ i : ℕ, 2 * f (i + 1) ≤ f i + f (i + 2))
    {j M : ℕ} (jLe : j ≤ M) :
    (M : ℝ) * f j ≤ ((M : ℝ) - (j : ℝ)) * f 0 + (j : ℝ) * f M := by
  let d (i : ℕ) := f (i + 1) - f i
  have differences : Monotone d := monotone_nat_of_le_succ fun i => by
    dsimp only [d]
    linarith only [convexStep i]
  have telescoping (i n : ℕ) :
      (∑ k ∈ Finset.range n, d (i + k)) = f (i + n) - f i := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        change f (i + n) - f i + (f (i + n + 1) - f (i + n)) = f (i + n + 1) - f i
        ring
  have leftBound : f j - f 0 ≤ (j : ℝ) * d j := by
    calc
      _ = ∑ i ∈ Finset.range j, d (0 + i) := by simpa only [Nat.zero_add] using (telescoping 0 j).symm
      _ ≤ ∑ _i ∈ Finset.range j, d j := by
        apply Finset.sum_le_sum
        intro i hi
        exact differences (by simpa only [Nat.zero_add] using (Finset.mem_range.mp hi).le)
      _ = _ := by simp
  have rightBound : ((M - j : ℕ) : ℝ) * d j ≤ f M - f j := by
    calc
      _ = ∑ _i ∈ Finset.range (M - j), d j := by simp
      _ ≤ ∑ i ∈ Finset.range (M - j), d (j + i) :=
        Finset.sum_le_sum (fun i _ => differences (Nat.le_add_right j i))
      _ = _ := by rw [telescoping, Nat.add_sub_of_le jLe]
  have cross :
      ((M - j : ℕ) : ℝ) * (f j - f 0) ≤ (j : ℝ) * (f M - f j) := by
    calc
      _ ≤ ((M - j : ℕ) : ℝ) * ((j : ℝ) * d j) :=
        mul_le_mul_of_nonneg_left leftBound (Nat.cast_nonneg _)
      _ = (j : ℝ) * (((M - j : ℕ) : ℝ) * d j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left rightBound (Nat.cast_nonneg _)
  rw [Nat.cast_sub jLe] at cross
  nlinarith only [cross]

/-- The source's dyadic width 2^(j/2) σ. -/
def dyadicWidth (σ : ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ ((j : ℝ) / 2) * σ

/-- The source's natural ceiling of 4 log₂(1/σ). -/
def scaleCount (σ : ℝ) : ℕ :=
  Nat.ceil (4 * (Real.log (1 / σ) / Real.log 2))

theorem dyadicWidth_pos {σ : ℝ} (σPositive : 0 < σ) (j : ℕ) : 0 < dyadicWidth σ j :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) σPositive

theorem dyadicWidth_succ (σ : ℝ) (j : ℕ) :
    dyadicWidth σ (j + 1) = Real.sqrt 2 * dyadicWidth σ j := by
  unfold dyadicWidth
  rw [Nat.cast_succ, add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.sqrt_eq_rpow]
  ring

theorem dyadicWidth_add_two (σ : ℝ) (j : ℕ) :
    dyadicWidth σ (j + 2) = 2 * dyadicWidth σ j := by
  change dyadicWidth σ ((j + 1) + 1) = _
  rw [dyadicWidth_succ, dyadicWidth_succ, ← mul_assoc, ← pow_two,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem log_dyadicWidth {σ : ℝ} (σPositive : 0 < σ) (j : ℕ) :
    Real.log (dyadicWidth σ j) = (j : ℝ) / 2 * Real.log 2 + Real.log σ := by
  rw [dyadicWidth, Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne' σPositive.ne',
    Real.log_rpow (by norm_num)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem theta_positive (L : Submodule ℤ E) [DiscreteTopology L]
    {a : ℝ} (aPositive : 0 < a) : 0 < theta L a 0 := by
  have zeroTerm : gaussianWeight a ((0 : L) : E) = 1 := by simp [gaussianWeight]
  have oneBound : gaussianWeight a ((0 : L) : E) ≤ ∑' v : L, gaussianWeight a (v : E) :=
    (summable_gaussianWeight L aPositive).le_tsum (0 : L) (fun _ _ => Real.exp_nonneg _)
  rw [zeroTerm, ← theta_eq_tsum_weight L a] at oneBound
  exact zero_lt_one.trans_le oneBound

/-- Taking logarithms in (3) gives the convex sequence on consecutive
dyadic widths, with no interpolation assumption. -/
theorem log_theta_dyadic_convex (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ : ℝ} (σPositive : 0 < σ) (j : ℕ) :
    2 * Real.log (theta L (dyadicWidth σ (j + 1)) 0) ≤
      Real.log (theta L (dyadicWidth σ j) 0) + Real.log (theta L (dyadicWidth σ (j + 2)) 0) := by
  have comparison : theta L (dyadicWidth σ (j + 1)) 0 ^ 2 ≤
      theta L (dyadicWidth σ j) 0 * theta L (dyadicWidth σ (j + 2)) 0 := by
    rw [dyadicWidth_succ, dyadicWidth_add_two]
    exact gaussian_logConvexity_eq_three L (dyadicWidth_pos σPositive j)
  have leftPos := theta_positive L (dyadicWidth_pos σPositive j)
  have middlePos := theta_positive L (dyadicWidth_pos σPositive (j + 1))
  have rightPos := theta_positive L (dyadicWidth_pos σPositive (j + 2))
  have logs := Real.log_le_log (pow_pos middlePos 2) comparison
  rw [Real.log_pow, Real.log_mul leftPos.ne' rightPos.ne'] at logs
  norm_num at logs
  exact logs

variable [MeasurableSpace E] [BorelSpace E]

/-- If the reciprocal of the terminal width is no larger than σ,
Poisson, (4), and D≥1/10 give the source's terminal bound. -/
theorem theta_terminal_width_bound (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ a : ℝ} (aPositive : 0 < a) (reciprocalLe : a⁻¹ ≤ σ)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (dualMass : theta (integralDual L) σ 0 ≤ 2) :
    theta L a 0 ≤ 20 * a ^ Module.finrank ℝ E := by
  let : DiscreteTopology (integralDual L) := integralDual_discrete L
  have dualBound := (theta_mono_width (integralDual L) (inv_pos.mpr aPositive) reciprocalLe).trans dualMass
  have covolumePositive : 0 < ZLattice.covolume L := (by norm_num : (0 : ℝ) < 1 / 10).trans_le covolumeLower
  calc
    _ = a ^ Module.finrank ℝ E / ZLattice.covolume L * theta (integralDual L) a⁻¹ 0 :=
      gaussian_poisson_eq_one L aPositive
    _ ≤ a ^ Module.finrank ℝ E / ZLattice.covolume L * 2 :=
      mul_le_mul_of_nonneg_left dualBound (div_nonneg (pow_nonneg aPositive.le _) covolumePositive.le)
    _ ≤ a ^ Module.finrank ℝ E / (1 / 10 : ℝ) * 2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (pow_nonneg aPositive.le _) (by norm_num) covolumeLower)
        zero_le_two
    _ = _ := by ring

/-- R189 equation (6), with the exact dyadic cutoff and exponent.
The explicit large-rank threshold is one sufficient witness. -/
theorem theta_intermediate_width_eq_six (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {σ : ℝ} (σPositive : 0 < σ) (rankLarge : 8192 ≤ Module.finrank ℝ E)
    (σRank : σ ≤ 1 / (Module.finrank ℝ E : ℝ))
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (initialMass : theta L σ 0 ≤ 2) (dualMass : theta (integralDual L) σ 0 ≤ 2)
    {j : ℕ} (jLe : j ≤ scaleCount σ) :
    theta L (dyadicWidth σ j) 0 ≤
      20 * ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ ((51 / 100 : ℝ) * (Module.finrank ℝ E : ℝ)) := by
  let ell := Real.log (1 / σ) / Real.log 2
  let M := scaleCount σ
  let k := (51 / 100 : ℝ) * (Module.finrank ℝ E : ℝ)
  have jLeM : j ≤ M := jLe
  have realRankBig : (8192 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast rankLarge
  have σSmall : σ ≤ (1 / 8192 : ℝ) :=
    σRank.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) realRankBig)
  have logTwoPositive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ellLog : ell * Real.log 2 = -Real.log σ := by
    dsimp only [ell]
    rw [div_mul_cancel₀ _ logTwoPositive.ne', one_div, Real.log_inv]
  have σLogBound : Real.log σ ≤ -(13 * Real.log 2) := calc
    _ ≤ Real.log (((2 : ℝ) ^ (13 : ℕ))⁻¹) :=
      Real.log_le_log σPositive (σSmall.trans_eq (by norm_num))
    _ = _ := by rw [Real.log_inv, Real.log_pow]; norm_num
  have ellLarge : 13 ≤ ell := by
    apply (mul_le_mul_iff_left₀ logTwoPositive).mp
    rw [ellLog]
    linarith only [σLogBound]
  have MLower : 4 * ell ≤ (M : ℝ) := Nat.le_ceil _
  have MUpper : (M : ℝ) ≤ 4 * ell + 1 :=
    (Nat.ceil_lt_add_one (by linarith only [ellLarge] : 0 ≤ 4 * ell)).le
  have MLarge : 50 ≤ (M : ℝ) := by linarith only [MLower, ellLarge]
  have MPositive : 0 < (M : ℝ) := by linarith only [MLarge]
  have terminalPos := dyadicWidth_pos σPositive M
  have inverseσLe : 1 / σ ≤ dyadicWidth σ M := by
    apply (Real.log_le_log_iff (one_div_pos.mpr σPositive) terminalPos).mp
    rw [one_div, Real.log_inv, log_dyadicWidth σPositive]
    have scaled := mul_le_mul_of_nonneg_right MLower logTwoPositive.le
    rw [mul_assoc, ellLog] at scaled
    linarith only [scaled]
  have reciprocalLe : (dyadicWidth σ M)⁻¹ ≤ σ := by
    simpa only [one_div, inv_inv] using (inv_anti₀ (one_div_pos.mpr σPositive) inverseσLe)
  have endpoint := theta_terminal_width_bound L terminalPos reciprocalLe covolumeLower dualMass
  have logEndpoint : Real.log (dyadicWidth σ M) ≤
      (51 / 100 : ℝ) * ((M : ℝ) / 2 * Real.log 2) := by
    rw [log_dyadicWidth σPositive]
    have slope : (49 / 200 : ℝ) * (M : ℝ) ≤ ell := by linarith only [MUpper, MLarge]
    have scaled := mul_le_mul_of_nonneg_right slope logTwoPositive.le
    rw [ellLog] at scaled
    linarith only [scaled]
  let f (i : ℕ) := Real.log (theta L (dyadicWidth σ i) 0)
  have initialLog : f 0 ≤ Real.log 20 := by
    change Real.log (theta L (dyadicWidth σ 0) 0) ≤ Real.log 20
    have atZero : dyadicWidth σ 0 = σ := by simp [dyadicWidth]
    rw [atZero]
    exact Real.log_le_log (theta_positive L σPositive) (initialMass.trans (by norm_num))
  have terminalLog : f M ≤ Real.log 20 + k * ((M : ℝ) / 2 * Real.log 2) := by
    calc
      f M ≤ Real.log (20 * dyadicWidth σ M ^ Module.finrank ℝ E) :=
        Real.log_le_log (theta_positive L terminalPos) endpoint
      _ = Real.log 20 + (Module.finrank ℝ E : ℝ) * Real.log (dyadicWidth σ M) := by
        rw [Real.log_mul (by norm_num : (20 : ℝ) ≠ 0) (pow_ne_zero _ terminalPos.ne'), Real.log_pow]
      _ ≤ Real.log 20 + (Module.finrank ℝ E : ℝ) * ((51 / 100 : ℝ) * ((M : ℝ) / 2 * Real.log 2)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left logEndpoint (Nat.cast_nonneg _))
      _ = _ := by dsimp only [k]; ring
  have realJLe : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast jLeM
  have chord :=
    convex_nat_sequence_chord f (log_theta_dyadic_convex L σPositive) jLeM
  have bound : f j ≤ Real.log 20 + k * ((j : ℝ) / 2 * Real.log 2) := by
    apply (mul_le_mul_iff_right₀ MPositive).mp
    calc
      _ ≤ ((M : ℝ) - (j : ℝ)) * f 0 + (j : ℝ) * f M := chord
      _ ≤ ((M : ℝ) - (j : ℝ)) * Real.log 20 +
          (j : ℝ) * (Real.log 20 + k * ((M : ℝ) / 2 * Real.log 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left initialLog (sub_nonneg.mpr realJLe))
          (mul_le_mul_of_nonneg_left terminalLog (Nat.cast_nonneg _))
      _ = _ := by ring
  have powerPositive : 0 < (2 : ℝ) ^ ((j : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have targetPositive : 0 < 20 * ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ k :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos powerPositive k)
  change theta L (dyadicWidth σ j) 0 ≤ 20 * ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ k
  apply (Real.log_le_log_iff (theta_positive L (dyadicWidth_pos σPositive j)) targetPositive).mp
  rw [Real.log_mul (by norm_num : (20 : ℝ) ≠ 0) (Real.rpow_pos_of_pos powerPositive k).ne',
    Real.log_rpow powerPositive, Real.log_rpow (by norm_num)]
  exact bound

end
end KiwiLean.R189.IntermediateScaleGaussian
