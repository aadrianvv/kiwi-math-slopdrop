import KiwiLean.R189.WindingContraction

/-!
# The sampling shell: the common estimates and the upper tail

The source's inverse-length law is kept literal. These ingredients
prove the upper norm tail and supply the pointwise cap used for both
types of lower norm band (§2.1, PROOF.md:136–149).
-/

noncomputable section

open Set Module MeasureTheory
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.WindingMassComparison
open KiwiLean.R189.WindingExpectation KiwiLean.R189.WindingOutsideScales
open KiwiLean.R189.WindingContractionArithmetic KiwiLean.R189.WindingContraction

namespace KiwiLean.R189.WindingShellCore

/-- The nominal length (g=B\sqrt{h/(2π)}). -/
def shellRadius (h : ℕ) (B : ℝ) : ℝ := B * peelRadius (h : ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Probability of an event under the actual nonzero inverse-norm law. -/
def eventMass (L : Submodule ℤ E) (B : ℝ) (A : Set (NonzeroPoint L)) : ℝ :=
  ∑' v : NonzeroPoint L, A.indicator (sampleProbability B) v

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem eventWeight_nonneg (L : Submodule ℤ E) (B : ℝ) (A : Set (NonzeroPoint L))
    (v : NonzeroPoint L) : 0 ≤ A.indicator (sampleProbability B) v := by
  by_cases hv : v ∈ A
  · rw [Set.indicator_of_mem hv]
    exact sampleProbability_nonneg L B v
  · rw [Set.indicator_of_notMem hv]

theorem eventWeight_summable (L : Submodule ℤ E) [DiscreteTopology L] [Nontrivial L]
    {B : ℝ} (BPositive : 0 < B) (A : Set (NonzeroPoint L)) :
    Summable (A.indicator (sampleProbability B)) := by
  exact (sampleProbability_hasSum_one L BPositive).summable.of_nonneg_of_le
    (eventWeight_nonneg L B A) fun v => by
      by_cases hv : v ∈ A
      · rw [Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv]
        exact sampleProbability_nonneg L B v

theorem shellRadius_positive {h : ℕ} {σ B s : ℝ} (P : PeelScales h σ B s) :
    0 < shellRadius h B :=
  mul_pos P.B_positive (Real.sqrt_pos.mpr (div_pos P.rank_real_positive Real.two_pi_pos))

/-- The reciprocal sampling mass costs at most (2g/Z). -/
theorem reciprocal_sampleNormalizer_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L]
    {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (massDual : theta (integralDual L) σ 0 ≤ 2) :
    1 / sampleNormalizer L B ≤ 2 * shellRadius (Module.finrank ℝ E) B / theta L B 0 := by
  let h := Module.finrank ℝ E
  let W := sampleNormalizer L B
  let Z := theta L B 0
  let r := peelRadius (h : ℝ)
  have WPositive : 0 < W := sampleNormalizer_pos L P.B_positive
  have ZPositive : 0 < Z := zero_lt_one.trans_le (one_le_theta L P.B_positive)
  have gPositive : 0 < shellRadius h B := shellRadius_positive P
  have correctionLe : peelCorrection h ≤ 2 := by
    have x := peelCorrection_le P.rankLarge
    have one : 1 / (h : ℝ) ≤ 1 := (div_le_iff₀ P.rank_real_positive).mpr
      (by linarith only [P.rank_real_large])
    linarith only [x, one]
  have comparison : Z / (s * W) ≤ peelCorrection h * (r * (B / s)) :=
    normalizedSamplingPrefactor_le L P massDual
  change 1 / W ≤ 2 * shellRadius h B / Z
  calc
    _ = (Z / (s * W)) * (s / Z) := by
      field_simp [ZPositive.ne', WPositive.ne', P.s_positive.ne']
    _ ≤ (peelCorrection h * (r * (B / s))) * (s / Z) :=
      mul_le_mul_of_nonneg_right comparison (div_nonneg P.s_positive.le ZPositive.le)
    _ = peelCorrection h * (shellRadius h B / Z) := by
      unfold shellRadius r
      field_simp [ZPositive.ne', P.s_positive.ne']
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right correctionLe (div_nonneg gPositive.le ZPositive.le)

/-- A pointwise comparison with a genuine Gaussian gives an event-mass
bound; this sums over all nonzero vectors and then adds the origin. -/
theorem eventMass_le_gaussian (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L] {σ B s C c : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s)
    (massDual : theta (integralDual L) σ 0 ≤ 2) (CPositive : 0 < C) (cNonnegative : 0 ≤ c)
    (A : Set (NonzeroPoint L)) (compare : ∀ v ∈ A, sampleWeight B v ≤ c * widthWeight C v.1) :
    eventMass L B A ≤ c * (2 * shellRadius (Module.finrank ℝ E) B) * (theta L C 0 / theta L B 0) := by
  let W := sampleNormalizer L B
  let Z := theta L B 0
  let g := shellRadius (Module.finrank ℝ E) B
  have WPositive : 0 < W := sampleNormalizer_pos L P.B_positive
  have cRatioNonnegative : 0 ≤ c / W := div_nonneg cNonnegative WPositive.le
  have bound (v : NonzeroPoint L) : A.indicator (sampleProbability B) v ≤ (c / W) * widthWeight C v.1 := by
    by_cases hv : v ∈ A
    · rw [Set.indicator_of_mem hv]
      calc
        _ ≤ (c * widthWeight C v.1) / W := div_le_div_of_nonneg_right (compare v hv) WPositive.le
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hv]
      exact mul_nonneg cRatioNonnegative (Real.exp_nonneg _)
  have widthSummable := widthWeight_summable L CPositive
  have widthSub : Summable fun v : NonzeroPoint L => widthWeight C v.1 :=
    widthSummable.comp_injective Subtype.val_injective
  have widthLe : (∑' v : NonzeroPoint L, widthWeight C v.1) ≤ theta L C 0 := by
    rw [theta_eq_tsum_weight]
    exact widthSummable.tsum_subtype_le _ {v : L | v ≠ 0} (fun _ => Real.exp_nonneg _)
  have thetaNonnegative : 0 ≤ theta L C 0 := (zero_le_one.trans (one_le_theta L CPositive))
  calc
    _ ≤ ∑' v : NonzeroPoint L, (c / W) * widthWeight C v.1 :=
      (eventWeight_summable L P.B_positive A).tsum_le_tsum bound (widthSub.mul_left _)
    _ ≤ (c / W) * theta L C 0 := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left widthLe cRatioNonnegative
    _ = c * (1 / W) * theta L C 0 := by ring
    _ ≤ (c * (2 * g / Z)) * theta L C 0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (reciprocal_sampleNormalizer_le L P massDual) cNonnegative) thetaNonnegative
    _ = _ := by ring

/-- The zero-term denominator in Poisson costs nothing; the reciprocal
width hypothesis makes the remaining dual factor at most two. -/
theorem shell_theta_ratio_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ B X : ℝ} (BPositive : 0 < B) (XPositive : 0 < X)
    (massDual : theta (integralDual L) σ 0 ≤ 2) (dualWidth : X / B ≤ σ) :
    theta L (B / X) 0 / theta L B 0 ≤ 2 / X ^ Module.finrank ℝ E := by
  let : DiscreteTopology (integralDual L) := integralDual_discrete L
  have massLe := (theta_mono_width (integralDual L) (div_pos XPositive BPositive) dualWidth).trans massDual
  calc
    _ ≤ X ^ (-(Module.finrank ℝ E : ℤ)) * theta (integralDual L) (X / B) 0 :=
      theta_rescale_ratio_le L BPositive XPositive
    _ ≤ X ^ (-(Module.finrank ℝ E : ℤ)) * 2 :=
      mul_le_mul_of_nonneg_left massLe (zpow_nonneg XPositive.le _)
    _ = _ := by rw [zpow_neg, zpow_natCast]; ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A radius (C\sqrt{h/(2π)}) implies Gaussian weight at least
(e^{-h/2}) at width C, by the exact squared radius. -/
theorem weight_from_radius_le (L : Submodule ℤ E) {H C : ℝ}
    (hNonnegative : 0 ≤ H) (CPositive : 0 < C) (v : L)
    (radius : ‖(v : E)‖ ≤ C * peelRadius H) :
    1 ≤ Real.exp (H / 2) * widthWeight C v := by
  have rSquared : (C * peelRadius H) ^ 2 = C ^ 2 * (H / (2 * Real.pi)) := by
    rw [mul_pow, peelRadius, Real.sq_sqrt (div_nonneg hNonnegative Real.two_pi_pos.le)]
  have leSq := (sq_le_sq₀ (norm_nonneg (v : E)) (by unfold peelRadius; positivity)).mpr radius
  rw [rSquared] at leSq
  have energyBound :
      (Real.pi / C ^ 2) * ‖(v : E)‖ ^ 2 ≤ H / 2 := by
    calc
      _ ≤ (Real.pi / C ^ 2) * (C ^ 2 * (H / (2 * Real.pi))) :=
        mul_le_mul_of_nonneg_left leSq (by positivity)
      _ = _ := by field_simp [Real.pi_ne_zero, CPositive.ne']
  unfold widthWeight
  rw [← Real.exp_add, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by linarith only [energyBound])

/-- A coarse, finite tail budget that handles each term without Big-O. -/
theorem exp_decay_le_shell_quarter {H C a : ℝ} (hLarge : 8192 ≤ H)
    (CNonnegative : 0 ≤ C) (aPositive : 0 < a)
    (constantBudget : 4 * C * 720 * a ^ 6 ≤ (8192 : ℝ) ^ 5) :
    C * Real.exp (-(H / a)) ≤ 1 / (4 * H) := by
  have hPositive : 0 < H := by linarith
  calc
    _ ≤ C * (720 / (H / a) ^ 6) :=
      mul_le_mul_of_nonneg_left (exp_neg_le_six (div_pos hPositive aPositive)) CNonnegative
    _ = (C * 720 * a ^ 6) / H ^ 6 := by
      field_simp [hPositive.ne', aPositive.ne']
    _ ≤ (H ^ 5 / 4) / H ^ 6 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have p := constantBudget.trans (pow_le_pow_left₀ (by norm_num) hLarge 5)
      linarith only [p]
    _ = _ := by field_simp [hPositive.ne']

variable [MeasurableSpace E] [BorelSpace E]

/-- For norms over 2g, widening the ordinary Gaussian to √2B extracts
at least exp(−h) and the inverse-length factor is bounded by 1/(2g). -/
theorem winding_upperTail_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [Nontrivial L] {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s)
    (massDual : theta (integralDual L) σ 0 ≤ 2) :
    eventMass L B {v : NonzeroPoint L | 2 * shellRadius (Module.finrank ℝ E) B < ‖(v.1 : E)‖}
      ≤ 1 / (4 * (Module.finrank ℝ E : ℝ)) := by
  let h := Module.finrank ℝ E
  let H : ℝ := h
  let g := shellRadius h B
  let t := Real.sqrt 2 * B
  let Z := theta L B 0
  have gPositive : 0 < g := shellRadius_positive P
  have tPositive : 0 < t := mul_pos (Real.sqrt_pos.mpr (by norm_num)) P.B_positive
  have ZPositive : 0 < Z := zero_lt_one.trans_le (one_le_theta L P.B_positive)
  have sqrtTwoOne : (1 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have tLe : B ≤ t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right sqrtTwoOne P.B_positive.le
  have thetaRatio : theta L t 0 / Z ≤ (Real.sqrt 2) ^ h := by
    apply (div_le_iff₀ ZPositive).mpr
    have bound := theta_upper_by_width_ratio L P.B_positive tLe
    have ratio : t ^ h / B ^ h = (Real.sqrt 2) ^ h := by
      dsimp only [t]
      rw [mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ P.B_positive.ne')]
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
    field_simp [Real.pi_ne_zero, P.B_positive.ne']
    ring
  have cmp (v : NonzeroPoint L) (large : 2 * g < ‖(v.1 : E)‖) :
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
  change eventMass L B A ≤ 1 / (4 * H)
  calc
    _ ≤ (Real.exp (-H) / (2 * g)) * (2 * g) * (theta L t 0 / Z) :=
      eventMass_le_gaussian L P massDual tPositive (by positivity) A cmp
    _ = Real.exp (-H) * (theta L t 0 / Z) := by
      rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero gPositive.ne')]
    _ ≤ Real.exp (-H) * (Real.sqrt 2) ^ h := mul_le_mul_of_nonneg_left thetaRatio (Real.exp_nonneg _)
    _ = Real.exp (-H + (H / 2 * Real.log 2)) := by rw [factorEq, Real.exp_add]
    _ ≤ Real.exp (-(H / 2)) := by
      apply Real.exp_le_exp.mpr
      have upper := mul_le_mul_of_nonneg_left log_two_bounds.2
        (show 0 ≤ H / 2 from by positivity)
      linarith only [upper, show 0 ≤ H from Nat.cast_nonneg _]
    _ = 1 * Real.exp (-(H / 2)) := (one_mul _).symm
    _ ≤ _ := exp_decay_le_shell_quarter P.rank_real_large (by norm_num) (by norm_num) (by norm_num)

end KiwiLean.R189.WindingShellCore
