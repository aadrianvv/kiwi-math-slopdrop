module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import KiwiLean.R189.SmallScaleGaussian
public import KiwiLean.R189.WindingNormalizer
public import KiwiLean.R189.WindingOutsideScales

@[expose] public section

/-!
# R189: the actual central substitution in (12)

Use the literal coprime pair (1,0) in (11), so X=√(1+u²)
with u=(B/s)τ. The dual mass is bounded by (5) at width X/B.
The substitution has Jacobian s/B and maps the central interval
onto [-1,1]. This cancels B/s in the finite prefactor from (8).
The explicit corrections are kept, not hidden in Big-O.

This module proves the central reduction only. It does not
estimate the resulting kernel by the large-energy tail or the
beta/gamma moment calculation, and does not prove contraction.
-/

namespace KiwiLean.R189.WindingCentralReduction

open Set MeasureTheory Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.SmallScaleGaussian
open KiwiLean.R189.WindingMassComparison KiwiLean.R189.WindingExpectation
open KiwiLean.R189.WindingNormalizer KiwiLean.R189.WindingOutsideScales
open KiwiLean.R189.WindingBandIntegral

noncomputable section

/-- The central part |τ|≤s/B of the source decomposition. -/
def centralWindow (B s : ℝ) : Set ℝ := Icc (-(s / B)) (s / B)

def centralY (u : ℝ) : ℝ := 1 + u ^ 2

def centralEnergyScale (h : ℕ) : ℝ := Real.exp (200 / (h : ℝ))

/-- Uniform finite error for the dual factor, from X≤√2 and (5). -/
def centralDualError (σ B : ℝ) : ℝ := (2 : ℝ) ^ (1 - (σ * B / Real.sqrt 2) ^ 2)

theorem centralY_positive (u : ℝ) : 0 < centralY u :=
  add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)

theorem centralY_le_two {u : ℝ} (bound : |u| ≤ 1) : centralY u ≤ 2 := by
  have square := (sq_le_sq₀ (abs_nonneg u) zero_le_one).mpr bound
  rw [sq_abs, one_pow] at square
  change 1 + u ^ 2 ≤ 2
  linarith only [square]

theorem central_scale_one_zero (B s τ : ℝ) :
    windingScale B s τ 1 0 = Real.sqrt (centralY ((B / s) * τ)) := by
  simp only [windingScale, centralY, Int.cast_one, Int.cast_zero, one_pow,
    mul_one, zero_sub, neg_sq, mul_pow]

theorem central_coordinate_in_unit {B s τ : ℝ} (BPositive : 0 < B) (sPositive : 0 < s)
    (τCentral : τ ∈ centralWindow B s) : |(B / s) * τ| ≤ 1 := by
  have τAbs : |τ| ≤ s / B := abs_le.mpr τCentral
  have coefficientPositive := div_pos BPositive sPositive
  calc
    _ = (B / s) * |τ| := by rw [abs_mul, abs_of_pos coefficientPositive]
    _ ≤ (B / s) * (s / B) := mul_le_mul_of_nonneg_left τAbs coefficientPositive.le
    _ = _ := by field_simp [BPositive.ne', sPositive.ne']

theorem centralWindow_subset_unit {h : ℕ} {σ B s : ℝ} (P : PeelScales h σ B s) :
    centralWindow B s ⊆ Icc (-(1 / 2) : ℝ) (1 / 2) := by
  have ratioSmall : s / B ≤ (1 / 2 : ℝ) := by
    calc
      _ ≤ σ / B := div_le_div_of_nonneg_right P.s_le_sigma P.B_positive.le
      _ ≤ σ / (1 / σ ^ 5) := div_le_div_of_nonneg_left P.sigmaPositive.le
        (div_pos zero_lt_one (pow_pos P.sigmaPositive 5)) P.BLower
      _ = σ ^ 6 := by field_simp [P.sigmaPositive.ne']
      _ ≤ (1 / 2 : ℝ) ^ 6 := pow_le_pow_left₀ P.sigmaPositive.le P.sigma_half 6
      _ ≤ _ := by norm_num
  intro τ τCentral
  exact abs_le.mp ((abs_le.mpr τCentral).trans ratioSmall)

/-- Exact Jacobian and endpoint transformation for the central interval. -/
theorem central_interval_substitution (f : ℝ → ℝ) {B s : ℝ}
    (BPositive : 0 < B) (sPositive : 0 < s) :
    (∫ τ in centralWindow B s, f ((B / s) * τ)) =
      (s / B) * (∫ u in (-1 : ℝ)..(1 : ℝ), f u) := by
  have endpoints : -(s / B) ≤ s / B := by linarith only [div_pos sPositive BPositive]
  rw [centralWindow, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le endpoints]
  rw [intervalIntegral.integral_comp_mul_left f (div_pos BPositive sPositive).ne']
  have cancel : (B / s) * (s / B) = 1 := by field_simp [BPositive.ne', sPositive.ne']
  rw [mul_neg, cancel, inv_div, smul_eq_mul]

/-- Exact conversion of the integer inverse-rank power X⁻ʰ to the
real power y^(-h/2). -/
theorem central_inverse_rank_power (h : ℕ) (u : ℝ) :
    (Real.sqrt (centralY u)) ^ (-(h : ℤ)) = centralY u ^ (-(h : ℝ) / 2) := by
  let y := centralY u
  have yPositive := centralY_positive u
  change (Real.sqrt y) ^ (-(h : ℤ)) = y ^ (-(h : ℝ) / 2)
  rw [zpow_neg, zpow_natCast, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (y ^ ((1 : ℝ) / 2)) h,
    ← Real.rpow_mul yPositive.le, ← Real.rpow_neg yPositive.le]
  congr 1
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The literal energy l_z from (12). -/
def centralEnergy (σ : ℝ) (z : E) : ℝ :=
  Real.pi * ‖z‖ ^ 2 / σ ^ 2

/-- The literal integrand in (12), without its leading square root. -/
def centralKernel (L : Submodule ℤ E) (σ u : ℝ) : ℝ :=
  centralY u ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    ∑' z : L, Real.exp (-(centralEnergyScale (Module.finrank ℝ E) * centralEnergy σ (z : E)) / centralY u)

omit [FiniteDimensional ℝ E] in
theorem centralKernel_nonneg (L : Submodule ℤ E) (σ u : ℝ) : 0 ≤ centralKernel L σ u :=
  mul_nonneg (Real.rpow_nonneg (centralY_positive u).le _) (tsum_nonneg fun _ => Real.exp_nonneg _)

omit [FiniteDimensional ℝ E] in
/-- The exact identity a=e^(200/h) comes from squaring the source's
s=σ exp(-100/h), not from an asymptotic width approximation. -/
theorem centralKernel_eq_theta (L : Submodule ℤ E) {σ B s : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s) (u : ℝ) :
    centralKernel L σ u = centralY u ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      theta L (s * Real.sqrt (centralY u)) 0 := by
  let h := Module.finrank ℝ E
  let y := centralY u
  let a := centralEnergyScale h
  have yPositive : 0 < y := centralY_positive u
  have aPositive : 0 < a := Real.exp_pos _
  have widthSquare : s ^ 2 = σ ^ 2 * a⁻¹ := by
    change s ^ 2 = σ ^ 2 * (Real.exp (200 / (h : ℝ)))⁻¹
    rw [P.sDefinition, mul_pow, pow_two (Real.exp (-(100 / (h : ℝ)))), ← Real.exp_add]
    rw [show -(100 / (h : ℝ)) + -(100 / (h : ℝ)) = -(200 / (h : ℝ)) by ring, Real.exp_neg]
  have term (z : L) : Real.exp (-(a * centralEnergy σ (z : E)) / y) =
      gaussianWeight (s * Real.sqrt y) (z : E) := by
    rw [gaussianWeight, centralEnergy, mul_pow, Real.sq_sqrt yPositive.le, widthSquare]
    congr 1
    field_simp [P.sigmaPositive.ne', yPositive.ne', aPositive.ne']
  change y ^ (-(h : ℝ) / 2) * (∑' z : L, Real.exp (-(a * centralEnergy σ (z : E)) / y)) =
    y ^ (-(h : ℝ) / 2) * theta L (s * Real.sqrt y) 0
  rw [theta_eq_tsum_weight]
  exact congrArg (fun x : ℝ => y ^ (-(h : ℝ) / 2) * x) (tsum_congr term)

/-- In particular, the literal kernel in (12) is integrable on every
compact interval; continuity follows from the actual width derivative. -/
theorem centralKernel_continuous (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ B s : ℝ} (P : PeelScales (Module.finrank ℝ E) σ B s) :
    Continuous (centralKernel L σ) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have yContinuous : Continuous centralY := by unfold centralY; fun_prop
  have factorContinuous :
      Continuous (fun u => centralY u ^ (-(Module.finrank ℝ E : ℝ) / 2)) :=
    yContinuous.rpow_const (fun u => Or.inl (centralY_positive u).ne')
  have widthContinuous : Continuous (fun u => s * Real.sqrt (centralY u)) :=
    continuous_const.mul (Real.continuous_sqrt.comp yContinuous)
  have thetaOn : ContinuousOn (fun width => theta L width 0) (Ioi (0 : ℝ)) :=
    fun width widthPos => (hasDerivAt_theta_origin L widthPos).continuousAt.continuousWithinAt
  have thetaContinuous : Continuous (fun u => theta L (s * Real.sqrt (centralY u)) 0) :=
    continuousOn_univ.mp (thetaOn.comp widthContinuous.continuousOn
      (fun u _ => mul_pos P.s_positive (Real.sqrt_pos.2 (centralY_positive u))))
  have identity : centralKernel L σ = fun u =>
      centralY u ^ (-(Module.finrank ℝ E : ℝ) / 2) * theta L (s * Real.sqrt (centralY u)) 0 :=
    funext (centralKernel_eq_theta L P)
  rw [identity]
  exact factorContinuous.mul thetaContinuous

/-- The width restriction needed to invoke (5) uniformly in the
central interval. -/
theorem central_root_dual_upper_le_sigma {h : ℕ} {σ B s : ℝ}
    (P : PeelScales h σ B s) : Real.sqrt 2 / B ≤ σ := by
  have sqrtLeTwo : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have σLeOne : σ ≤ 1 := P.sigma_half.trans (by norm_num)
  have σSquare : σ ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ P.sigmaPositive.le σLeOne 2
  have twoLeUpper : (2 : ℝ) ≤ 2 / σ ^ 2 := (le_div_iff₀ (pow_pos P.sigmaPositive 2)).mpr
    (by norm_num at σSquare ⊢; linarith only [σSquare])
  exact P.band_dual_width_le (sqrtLeTwo.trans twoLeUpper)

/-- Pointwise central comparison from the actual (11), with the dual
factor bounded by the actual (5). -/
theorem winding_ratio_central_pointwise (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {σ B s τ : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s)
    (dualMass : theta (integralDual L) σ 0 ≤ 2) (τCentral : τ ∈ centralWindow B s) :
    windingJointMass L B s τ / theta L B 0 ≤
      (1 + centralDualError σ B) * centralKernel L σ ((B / s) * τ) := by
  let : DiscreteTopology (integralDual L) := integralDual_discrete L
  let u := (B / s) * τ
  let X := Real.sqrt (centralY u)
  have XPositive : 0 < X := Real.sqrt_pos.2 (centralY_positive u)
  have XLe : X ≤ Real.sqrt 2 := Real.sqrt_le_sqrt
    (centralY_le_two (central_coordinate_in_unit P.B_positive P.s_positive τCentral))
  have widthPositive := div_pos XPositive P.B_positive
  have widthLeSqrt : X / B ≤ Real.sqrt 2 / B := div_le_div_of_nonneg_right XLe P.B_positive.le
  have uniform : σ * B / Real.sqrt 2 ≤ σ / (X / B) := by
    rw [← div_div_eq_mul_div]
    exact div_le_div_of_nonneg_left P.sigmaPositive.le widthPositive widthLeSqrt
  have uniformNonnegative : 0 ≤ σ * B / Real.sqrt 2 :=
    div_nonneg (mul_nonneg P.sigmaPositive.le P.B_positive.le) (Real.sqrt_nonneg _)
  have powerOrder := pow_le_pow_left₀ uniformNonnegative uniform 2
  have dualEstimate : theta (integralDual L) (X / B) 0 ≤ 1 + centralDualError σ B :=
    (theta_small_width_eq_five (integralDual L) widthPositive
      (widthLeSqrt.trans (central_root_dual_upper_le_sigma P)) dualMass).trans
      (add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (sub_le_sub_left powerOrder 1)))
  have actual := winding_mass_bound_eq_eleven L P.B_positive P.s_positive τ
    (isCoprime_one_left : IsCoprime (1 : ℤ) 0)
  have first : windingJointMass L B s τ / theta L B 0 ≤
      X ^ (-(Module.finrank ℝ E : ℤ)) * theta (integralDual L) (X / B) 0 * theta L (s * X) 0 := by
    simpa only [central_scale_one_zero] using actual.1.trans actual.2
  have thetaNonnegative : 0 ≤ theta L (s * X) 0 := tsum_nonneg fun _ => Real.exp_nonneg _
  calc
    _ ≤ _ := first
    _ ≤ X ^ (-(Module.finrank ℝ E : ℤ)) * (1 + centralDualError σ B) * theta L (s * X) 0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dualEstimate (zpow_nonneg XPositive.le _))
        thetaNonnegative
    _ = (1 + centralDualError σ B) *
        (centralY u ^ (-(Module.finrank ℝ E : ℝ) / 2) * theta L (s * X) 0) := by
      change (Real.sqrt (centralY u)) ^ (-(Module.finrank ℝ E : ℤ)) * _ * _ = _
      rw [central_inverse_rank_power]
      ring
    _ = _ := by rw [← centralKernel_eq_theta L P u]

/-- Actual central normalized integral and the literal kernel from (12),
with the finite dual correction and exact Jacobian. -/
theorem integral_winding_ratio_central_eq_twelve (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {σ B s : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s)
    (dualMass : theta (integralDual L) σ 0 ≤ 2) :
    (∫ τ in centralWindow B s, windingJointMass L B s τ / theta L B 0) ≤
      (s / B) * (1 + centralDualError σ B) *
        (∫ u in (-1 : ℝ)..(1 : ℝ), centralKernel L σ u) := by
  have hInt := (winding_ratio_integrable_unit L P.B_positive P.s_positive).mono_set
    (centralWindow_subset_unit P)
  have continuousComp : Continuous (fun τ => (1 + centralDualError σ B) *
      centralKernel L σ ((B / s) * τ)) :=
    continuous_const.mul ((centralKernel_continuous L P).comp (continuous_const.mul continuous_id))
  have boundInt : IntegrableOn (fun τ => (1 + centralDualError σ B) *
      centralKernel L σ ((B / s) * τ)) (centralWindow B s) volume := continuousComp.integrableOn_Icc
  calc
    _ ≤ ∫ τ in centralWindow B s,
        (1 + centralDualError σ B) * centralKernel L σ ((B / s) * τ) :=
      setIntegral_mono_on hInt boundInt measurableSet_Icc
        (fun _ h => winding_ratio_central_pointwise L P dualMass h)
    _ = _ := by
      rw [integral_const_mul, central_interval_substitution _ P.B_positive P.s_positive]
      ring

/-- The central contribution with the true sampling coefficient Z/(sW).
The Jacobian cancels B/s after using the actual Eq. (8). -/
theorem central_sampling_contribution_eq_twelve (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial L] {σ B s : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s)
    (dualMass : theta (integralDual L) σ 0 ≤ 2) :
    let Z := theta L B 0
    let W := sampleNormalizer L B
    let radius := Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * Real.pi))
    Z / (s * W) * (∫ τ in centralWindow B s, windingJointMass L B s τ / Z) ≤
      ((1 + centralDualError σ B) / (1 - 1 / Z) ^ ((3 : ℝ) / 2)) *
        (radius * ∫ u in (-1 : ℝ)..(1 : ℝ), centralKernel L σ u) := by
  intro Z W radius
  let correction := (1 - 1 / Z) ^ ((3 : ℝ) / 2)
  have ZGtOne : 1 < Z := one_lt_theta_of_nontrivial L P.B_positive
  have ZPositive : 0 < Z := zero_lt_one.trans ZGtOne
  have correctionPositive : 0 < correction := Real.rpow_pos_of_pos
    (sub_pos.mpr ((div_lt_iff₀ ZPositive).mpr (by simpa using ZGtOne))) _
  have radiusPositive : 0 < radius := Real.sqrt_pos.2 (div_pos P.rank_real_positive Real.two_pi_pos)
  have lowerSample : Z / (B * radius) * correction ≤ W :=
    sampleNormalizer_lower_bound_eq_eight L P.B_positive
  have coefficient : Z / (s * W) ≤ radius * (B / s) / correction := by
    have lowerPositive : 0 < s * (Z / (B * radius) * correction) :=
      mul_pos P.s_positive (mul_pos (div_pos ZPositive (mul_pos P.B_positive radiusPositive))
        correctionPositive)
    calc
      _ ≤ Z / (s * (Z / (B * radius) * correction)) :=
        div_le_div_of_nonneg_left ZPositive.le lowerPositive
          (mul_le_mul_of_nonneg_left lowerSample P.s_positive.le)
      _ = _ := by
        field_simp [ZPositive.ne', P.s_positive.ne', P.B_positive.ne', radiusPositive.ne',
          correctionPositive.ne']
  have centralNonnegative : 0 ≤ ∫ τ in centralWindow B s, windingJointMass L B s τ / Z :=
    integral_nonneg fun _ => div_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _) ZPositive.le
  have coefficientNonnegative : 0 ≤ radius * (B / s) / correction :=
    div_nonneg (mul_nonneg radiusPositive.le (div_nonneg P.B_positive.le P.s_positive.le))
      correctionPositive.le
  change _ ≤ (1 + centralDualError σ B) / correction *
    (radius * ∫ u in (-1 : ℝ)..(1 : ℝ), centralKernel L σ u)
  calc
    _ ≤ (radius * (B / s) / correction) *
        (∫ τ in centralWindow B s, windingJointMass L B s τ / Z) :=
      mul_le_mul_of_nonneg_right coefficient centralNonnegative
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_winding_ratio_central_eq_twelve L P dualMass)
      coefficientNonnegative
    _ = _ := by
      field_simp [P.s_positive.ne', P.B_positive.ne', correctionPositive.ne']

end
end KiwiLean.R189.WindingCentralReduction
