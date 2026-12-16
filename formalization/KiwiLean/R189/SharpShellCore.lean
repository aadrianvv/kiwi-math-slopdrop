import KiwiLean.R189.SharpSamplingNormalizer
import KiwiLean.R189.WindingShellBands

/-!
# R189 small peels: actual shell probability transfers

The source's sharp scale in SMALL-PEELS.md §1.1 only needs Bσ≥4
for the common sampling-normalizer comparison. We isolate the Gaussian
comparison with that input, then preserve the actual exponential
upper-tail budget rather than the old 1/(4H) bound.
-/

noncomputable section

open MeasureTheory Module Set
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.WindingMassComparison
open KiwiLean.R189.WindingExpectation KiwiLean.R189.WindingNormalizer
open KiwiLean.R189.WindingContractionArithmetic KiwiLean.R189.WindingShellCore
open KiwiLean.R189.SharpSamplingNormalizer

namespace KiwiLean.R189.SharpShellCore

/-- Only data about the input width and rank needed by shell estimates. -/
structure ShellScales (h : ℕ) (σ B : ℝ) : Prop where
  rankLarge : 8192 ≤ h
  sigmaPositive : 0 < σ
  bPositive : 0 < B
  widthProduct : 4 ≤ B * σ

namespace ShellScales

variable {h : ℕ} {σ B : ℝ} (P : ShellScales h σ B)
include P

theorem rank_real_large : (8192 : ℝ) ≤ (h : ℝ) := by exact_mod_cast P.rankLarge

theorem rank_real_positive : (0 : ℝ) < (h : ℝ) := by linarith only [P.rank_real_large]

theorem radius_positive : 0 < shellRadius h B :=
  mul_pos P.bPositive (Real.sqrt_pos.mpr (div_pos P.rank_real_positive Real.two_pi_pos))

end ShellScales

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual event probability under (8), after a genuine Gaussian
comparison on that event. -/
theorem sharp_eventMass_le_gaussian (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L] {σ B C c : ℝ}
    (P : ShellScales (Module.finrank ℝ E) σ B)
    (massDual : theta (integralDual L) σ 0 ≤ 2) (cPositive : 0 < C) (cNonnegative : 0 ≤ c)
    (A : Set (NonzeroPoint L)) (compare : ∀ v ∈ A, sampleWeight B v ≤ c * widthWeight C v.1) :
    eventMass L B A ≤ c * (2 * shellRadius (Module.finrank ℝ E) B) * (theta L C 0 / theta L B 0) := by
  let W := sampleNormalizer L B
  let Z := theta L B 0
  let g := shellRadius (Module.finrank ℝ E) B
  have wPositive : 0 < W := sampleNormalizer_pos L P.bPositive
  have cRatioNonnegative : 0 ≤ c / W := div_nonneg cNonnegative wPositive.le
  have major (v : NonzeroPoint L) : A.indicator (sampleProbability B) v ≤ (c / W) * widthWeight C v.1 := by
    by_cases here : v ∈ A
    · rw [Set.indicator_of_mem here]
      calc
        _ ≤ (c * widthWeight C v.1) / W := div_le_div_of_nonneg_right (compare v here) wPositive.le
        _ = _ := by ring
    · rw [Set.indicator_of_notMem here]
      exact mul_nonneg cRatioNonnegative (Real.exp_nonneg _)
  have widthSummable := widthWeight_summable L cPositive
  have partSummable : Summable fun v : NonzeroPoint L => widthWeight C v.1 :=
    widthSummable.comp_injective Subtype.val_injective
  have fullMass : (∑' v : NonzeroPoint L, widthWeight C v.1) ≤ theta L C 0 := by
    rw [theta_eq_tsum_weight]
    exact widthSummable.tsum_subtype_le _ {v : L | v ≠ 0} (fun _ => Real.exp_nonneg _)
  have reciprocal := sharp_reciprocal_sampleNormalizer_le L P.rankLarge
    P.sigmaPositive P.bPositive P.widthProduct massDual
  have thetaNonnegative : 0 ≤ theta L C 0 := zero_le_one.trans (one_le_theta L cPositive)
  calc
    _ ≤ ∑' v : NonzeroPoint L, (c / W) * widthWeight C v.1 :=
      (eventWeight_summable L P.bPositive A).tsum_le_tsum major (partSummable.mul_left _)
    _ ≤ (c / W) * theta L C 0 := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left fullMass cRatioNonnegative
    _ = c * (1 / W) * theta L C 0 := by ring
    _ ≤ (c * (2 * g / Z)) * theta L C 0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left reciprocal cNonnegative) thetaNonnegative
    _ = _ := by ring

/-- Counting an actual shell piece using a wider Gaussian. -/
theorem sharp_eventMass_le_capped_gaussian (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L] {σ B C lo : ℝ}
    (P : ShellScales (Module.finrank ℝ E) σ B)
    (massDual : theta (integralDual L) σ 0 ≤ 2) (cPositive : 0 < C) (loPositive : 0 < lo)
    (A : Set (NonzeroPoint L))
    (norms : ∀ v ∈ A, lo ≤ ‖(v.1 : E)‖ ∧ ‖(v.1 : E)‖ ≤ C * peelRadius (Module.finrank ℝ E : ℝ)) :
    eventMass L B A ≤ (Real.exp ((Module.finrank ℝ E : ℝ) / 2) / lo) *
      (2 * shellRadius (Module.finrank ℝ E) B) * (theta L C 0 / theta L B 0) := by
  refine sharp_eventMass_le_gaussian L P massDual cPositive (by positivity) A fun v here => ?_
  obtain ⟨normLower, normUpper⟩ := norms v here
  have actualLe : widthWeight B v.1 ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
  have countBound := weight_from_radius_le L (Nat.cast_nonneg _) cPositive v.1 normUpper
  calc
    _ ≤ 1 / ‖(v.1 : E)‖ := div_le_div_of_nonneg_right actualLe (norm_nonneg _)
    _ ≤ 1 / lo := div_le_div_of_nonneg_left zero_le_one loPositive normLower
    _ ≤ (Real.exp ((Module.finrank ℝ E : ℝ) / 2) * widthWeight C v.1) / lo :=
      div_le_div_of_nonneg_right countBound loPositive.le
    _ = _ := by ring

variable [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian widened to √2B bounds the mass above 2g. -/
theorem sharp_upper_tail_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [Nontrivial L] {σ B : ℝ} (P : ShellScales (Module.finrank ℝ E) σ B)
    (massDual : theta (integralDual L) σ 0 ≤ 2) :
    eventMass L B {v : NonzeroPoint L | 2 * shellRadius (Module.finrank ℝ E) B < ‖(v.1 : E)‖} ≤
      Real.exp (-((Module.finrank ℝ E : ℝ) / 2)) := by
  let h := Module.finrank ℝ E
  let H := (h : ℝ)
  let g := shellRadius h B
  let t := Real.sqrt 2 * B
  let Z := theta L B 0
  have gPositive : 0 < g := P.radius_positive
  have tPositive : 0 < t := mul_pos (Real.sqrt_pos.mpr (by norm_num)) P.bPositive
  have zPositive : 0 < Z := zero_lt_one.trans_le (one_le_theta L P.bPositive)
  have sqrtTwoOne : (1 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have tLe : B ≤ t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right sqrtTwoOne P.bPositive.le
  have thetaRatio : theta L t 0 / Z ≤ (Real.sqrt 2) ^ h := by
    apply (div_le_iff₀ zPositive).mpr
    have bound := theta_upper_by_width_ratio L P.bPositive tLe
    have ratio : t ^ h / B ^ h = (Real.sqrt 2) ^ h := by
      dsimp only [t]
      rw [mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ P.bPositive.ne')]
    rwa [ratio] at bound
  have factorEq : (Real.sqrt 2) ^ h = Real.exp (H / 2 * Real.log 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    change Real.exp (Real.log 2 * ((1 / 2 : ℝ) * H)) = _
    congr 1
    ring
  have widthHalf : Real.pi / t ^ 2 = (Real.pi / B ^ 2) / 2 := by
    dsimp only [t]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have limit : H = (Real.pi / B ^ 2 / 2) * (2 * g) ^ 2 := by
    dsimp only [g, shellRadius, peelRadius]
    rw [show 2 * (B * Real.sqrt ((h : ℝ) / (2 * Real.pi))) =
      (2 * B) * Real.sqrt ((h : ℝ) / (2 * Real.pi)) by ring, mul_pow,
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) Real.two_pi_pos.le)]
    field_simp [Real.pi_ne_zero, P.bPositive.ne']
    ring
  have compare (v : NonzeroPoint L) (large : 2 * g < ‖(v.1 : E)‖) :
      sampleWeight B v ≤ (Real.exp (-H) / (2 * g)) * widthWeight t v.1 := by
    have rSq := (sq_le_sq₀ (mul_nonneg zero_le_two gPositive.le) (norm_nonneg _)).mpr large.le
    have lowerEnergy : H ≤ (Real.pi / B ^ 2 / 2) * ‖(v.1 : E)‖ ^ 2 :=
      limit.le.trans (mul_le_mul_of_nonneg_left rSq (by positivity))
    have weightCmp : widthWeight B v.1 ≤ Real.exp (-H) * widthWeight t v.1 := by
      unfold widthWeight
      rw [widthHalf, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [lowerEnergy])
    calc
      _ ≤ widthWeight B v.1 / (2 * g) :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) large.le
      _ ≤ (Real.exp (-H) * widthWeight t v.1) / (2 * g) :=
        div_le_div_of_nonneg_right weightCmp (by positivity)
      _ = _ := by ring
  let A : Set (NonzeroPoint L) := {v | 2 * g < ‖(v.1 : E)‖}
  change eventMass L B A ≤ Real.exp (-(H / 2))
  calc
    _ ≤ (Real.exp (-H) / (2 * g)) * (2 * g) * (theta L t 0 / Z) :=
      sharp_eventMass_le_gaussian L P massDual tPositive (by positivity) A compare
    _ = Real.exp (-H) * (theta L t 0 / Z) := by
      rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero gPositive.ne')]
    _ ≤ Real.exp (-H) * (Real.sqrt 2) ^ h :=
      mul_le_mul_of_nonneg_left thetaRatio (Real.exp_nonneg _)
    _ = Real.exp (-H + (H / 2 * Real.log 2)) := by rw [factorEq, Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have upper := mul_le_mul_of_nonneg_left log_two_bounds.2
        (show 0 ≤ H / 2 from by positivity)
      linarith only [upper, show 0 ≤ H from Nat.cast_nonneg _]

end KiwiLean.R189.SharpShellCore
