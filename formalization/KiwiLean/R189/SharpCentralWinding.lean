import KiwiLean.R189.SharpPeelScales
import KiwiLean.R189.SharpCentralPrimal

/-!
# R189 small peels: the actual winding integral on the central window

For the genuine pair (1,0), X=√(1+u²) and u=(B/s)τ. The sharp
radius s=σe^(−2/H) produces A=e^(4/H) exactly. The dual mass
factor pays at most 1+(H+2)^(-2). The actual integral of E/Z
then has its Jacobian s/B canceled against B/s.

This proves the central contribution before the separate common
sampling-normalizer correction and the outside integral.
-/

noncomputable section

open MeasureTheory Module Set
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeGaussianPoisson
open KiwiLean.R189.GaussianMoment KiwiLean.R189.SmallScaleGaussian
open KiwiLean.R189.WindingMassComparison KiwiLean.R189.WindingBandIntegral
open KiwiLean.R189.WindingCentralReduction KiwiLean.R189.WindingContractionArithmetic
open KiwiLean.R189.SharpPeelScales KiwiLean.R189.SharpCentralScore
open KiwiLean.R189.SharpCentralPrimal KiwiLean.R189.SharpContractionBudget

namespace KiwiLean.R189.SharpCentralWinding

/-- The scalar hypotheses actually used on |τ|≤s/B. The weaker
product condition follows from the literal lower B and width cap. -/
structure CentralScales (h : ℕ) (σ B s : ℝ) : Prop where
  rankLarge : 8192 ≤ h
  sigmaPositive : 0 < σ
  sigmaCap : σ ≤ 1 / 8192
  productLower : 4 * Real.log ((h : ℝ) + 2) ≤ σ * B
  sDefinition : s = nextRadius h σ

theorem centralScales_of_sharp_inputs {h : ℕ} {β σ B : ℝ} (βPositive : 0 < β)
    (rankLarge : 8192 ≤ h) (σPositive : 0 < σ) (σCap : σ ≤ sharpCap β h)
    (BLower : 4 * σ ^ (-1 - β) ≤ B) : CentralScales h σ B (nextRadius h σ) := by
  have σFixed : σ ≤ 1 / (2 : ℝ) ^ 13 := σCap.trans (min_le_left _ _)
  have σLog : σ ≤ Real.log ((h : ℝ) + 2) ^ (-1 / β) := σCap.trans (min_le_right _ _)
  let v := Real.log ((h : ℝ) + 2)
  have vPositive : 0 < v := Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) h])
  have logarithm : v ≤ σ ^ (-β) := by
    have compare := Real.rpow_le_rpow_of_nonpos σPositive σLog (neg_nonpos.mpr βPositive.le)
    change (v ^ (-1 / β)) ^ (-β) ≤ σ ^ (-β) at compare
    rwa [← Real.rpow_mul vPositive.le,
      show (-1 / β) * (-β) = (1 : ℝ) by field_simp [βPositive.ne'], Real.rpow_one] at compare
  refine ⟨rankLarge, σPositive, σFixed.trans_eq (by norm_num), ?_, rfl⟩
  calc
    _ ≤ 4 * σ ^ (-β) := mul_le_mul_of_nonneg_left logarithm (by norm_num)
    _ = σ * (4 * σ ^ (-1 - β)) := by
      rw [show -1 - β = -1 + -β by ring, Real.rpow_add σPositive, Real.rpow_neg_one]
      field_simp [σPositive.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left BLower σPositive.le

namespace CentralScales

variable {h : ℕ} {σ B s : ℝ} (P : CentralScales h σ B s)
include P

theorem rank_real_large : (8192 : ℝ) ≤ (h : ℝ) := by exact_mod_cast P.rankLarge

theorem log_rank_one_le : 1 ≤ Real.log ((h : ℝ) + 2) :=
  (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith only [Real.exp_one_lt_three, P.rank_real_large])

theorem product_ge_four : 4 ≤ σ * B := by linarith only [P.log_rank_one_le, P.productLower]

theorem B_positive : 0 < B :=
  pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 4).trans_le P.product_ge_four)
    P.sigmaPositive.le

theorem s_positive : 0 < s := by rw [P.sDefinition]; exact nextRadius_pos P.sigmaPositive

theorem s_le_sigma : s ≤ σ := by
  rw [P.sDefinition]
  exact nextRadius_le h P.sigmaPositive.le

theorem width_upper : Real.sqrt 2 / B ≤ σ := by
  apply (div_le_iff₀ P.B_positive).mpr
  have sqrtLe : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact sqrtLe.trans ((by norm_num : (2 : ℝ) ≤ 4).trans P.product_ge_four)

theorem window_subset : centralWindow B s ⊆ Icc (-(1 / 2) : ℝ) (1 / 2) := by
  have σLeOne : σ ≤ 1 := P.sigmaCap.trans (by norm_num)
  have bLarge : 4 ≤ B := P.product_ge_four.trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right σLeOne P.B_positive.le)
  have ratio : s / B ≤ 1 / 2 :=
    (div_le_iff₀ P.B_positive).mpr (by linarith only [P.s_le_sigma, σLeOne, bLarge])
  intro τ hτ
  exact abs_le.mp ((abs_le.mpr hτ).trans ratio)

theorem dual_error_le : centralDualError σ B ≤ 1 / ((h : ℝ) + 2) ^ 2 := by
  let v := Real.log ((h : ℝ) + 2)
  have vNonnegative : 0 ≤ v := zero_le_one.trans P.log_rank_one_le
  have square :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) vNonnegative) P.productLower 2
  have sqLe : 8 * v ^ 2 ≤ (σ * B / Real.sqrt 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith only [square]
  calc
    _ ≤ (2 : ℝ) ^ (1 - 8 * v ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_left sqLe 1)
    _ ≤ _ := sharpDualError_le_inv_sq P.rank_real_large le_rfl

end CentralScales

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Equality to the real Gaussian at s√(1+u²), before estimating any
term: the exponent 4/H arises from squaring e^(−2/H). -/
theorem sharpCentralKernel_eq_theta (L : Submodule ℤ E) {σ s : ℝ}
    (σPositive : 0 < σ) (sDefinition : s = nextRadius (Module.finrank ℝ E) σ) (u : ℝ) :
    sharpCentralKernel L σ u = centralY u ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      theta L (s * Real.sqrt (centralY u)) 0 := by
  let H := (Module.finrank ℝ E : ℝ)
  let y := centralY u
  let A := Real.exp (4 / H)
  have yPositive : 0 < y := centralY_positive u
  have aPositive : 0 < A := Real.exp_pos _
  have widthSquare : s ^ 2 = σ ^ 2 * A⁻¹ := by
    rw [sDefinition, nextRadius, mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    change σ ^ 2 * Real.exp (-(2 / H) + -(2 / H)) = _
    rw [show -(2 / H) + -(2 / H) = -(4 / H) by ring, Real.exp_neg]
  rw [sharpCentralKernel, theta_eq_tsum_weight, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  change y ^ (-H / 2) * Real.exp (-(A * centralEnergy σ (z : E)) / y) =
    y ^ (-H / 2) * gaussianWeight (s * Real.sqrt y) (z : E)
  rw [gaussianWeight, centralEnergy, mul_pow, Real.sq_sqrt yPositive.le, widthSquare]
  congr 2
  field_simp [σPositive.ne', yPositive.ne', aPositive.ne']

theorem sharpCentralKernel_continuous (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {σ s : ℝ} (σPositive : 0 < σ) (sDefinition : s = nextRadius (Module.finrank ℝ E) σ) :
    Continuous (sharpCentralKernel L σ) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have sPos : 0 < s := by rw [sDefinition]; exact nextRadius_pos σPositive
  have yCont : Continuous centralY := by unfold centralY; fun_prop
  have powerCont : Continuous (fun u => centralY u ^ (-(Module.finrank ℝ E : ℝ) / 2)) :=
    yCont.rpow_const (fun u => Or.inl (centralY_positive u).ne')
  have widthCont : Continuous (fun u => s * Real.sqrt (centralY u)) :=
    continuous_const.mul (Real.continuous_sqrt.comp yCont)
  have thetaOn : ContinuousOn (fun width => theta L width 0) (Ioi (0 : ℝ)) :=
    fun width widthPos => (hasDerivAt_theta_origin L widthPos).continuousAt.continuousWithinAt
  have thetaCont : Continuous (fun u => theta L (s * Real.sqrt (centralY u)) 0) :=
    continuousOn_univ.mp (thetaOn.comp widthCont.continuousOn
      (fun u _ => mul_pos sPos (Real.sqrt_pos.mpr (centralY_positive u))))
  rw [funext (sharpCentralKernel_eq_theta L σPositive sDefinition)]
  exact powerCont.mul thetaCont

variable [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem sharpWinding_central_pointwise (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {σ B s τ : ℝ}
    (P : CentralScales (Module.finrank ℝ E) σ B s)
    (dualMass : theta (integralDual L) σ 0 ≤ 2) (inWindow : τ ∈ centralWindow B s) :
    windingJointMass L B s τ / theta L B 0 ≤
      (1 + 1 / ((Module.finrank ℝ E : ℝ) + 2) ^ 2) *
        sharpCentralKernel L σ ((B / s) * τ) := by
  let : DiscreteTopology (integralDual L) := integralDual_discrete L
  let H := (Module.finrank ℝ E : ℝ)
  let u := (B / s) * τ
  let X := Real.sqrt (centralY u)
  let d := 1 / (H + 2) ^ 2
  have XPositive : 0 < X := Real.sqrt_pos.mpr (centralY_positive u)
  have XLe : X ≤ Real.sqrt 2 := Real.sqrt_le_sqrt
    (centralY_le_two (central_coordinate_in_unit P.B_positive P.s_positive inWindow))
  have widthPositive := div_pos XPositive P.B_positive
  have widthLeSqrt : X / B ≤ Real.sqrt 2 / B := div_le_div_of_nonneg_right XLe P.B_positive.le
  have uniform : σ * B / Real.sqrt 2 ≤ σ / (X / B) := by
    rw [← div_div_eq_mul_div]
    exact div_le_div_of_nonneg_left P.sigmaPositive.le widthPositive widthLeSqrt
  have uniformNonneg : 0 ≤ σ * B / Real.sqrt 2 :=
    div_nonneg (mul_nonneg P.sigmaPositive.le P.B_positive.le) (Real.sqrt_nonneg _)
  have square := pow_le_pow_left₀ uniformNonneg uniform 2
  have dualEstimate : theta (integralDual L) (X / B) 0 ≤ 1 + d := by
    calc
      _ ≤ 1 + (2 : ℝ) ^ (1 - (σ / (X / B)) ^ 2) :=
        theta_small_width_eq_five (integralDual L) widthPositive (widthLeSqrt.trans P.width_upper) dualMass
      _ ≤ 1 + centralDualError σ B :=
        add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_left square 1))
      _ ≤ _ := add_le_add le_rfl P.dual_error_le
  have actual := winding_mass_bound_eq_eleven L P.B_positive P.s_positive τ
    (isCoprime_one_left : IsCoprime (1 : ℤ) 0)
  have first : windingJointMass L B s τ / theta L B 0 ≤
      X ^ (-(Module.finrank ℝ E : ℤ)) * theta (integralDual L) (X / B) 0 * theta L (s * X) 0 := by
    simpa only [central_scale_one_zero] using actual.1.trans actual.2
  have primalNonneg : 0 ≤ theta L (s * X) 0 := tsum_nonneg fun _ => Real.exp_nonneg _
  calc
    _ ≤ _ := first
    _ ≤ X ^ (-(Module.finrank ℝ E : ℤ)) * (1 + d) * theta L (s * X) 0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dualEstimate (zpow_nonneg XPositive.le _))
        primalNonneg
    _ = (1 + d) * (centralY u ^ (-H / 2) * theta L (s * X) 0) := by
      change (Real.sqrt (centralY u)) ^ (-(Module.finrank ℝ E : ℤ)) * _ * _ = _
      rw [central_inverse_rank_power]
      ring
    _ = _ := by rw [← sharpCentralKernel_eq_theta L P.sigmaPositive P.sDefinition u]

/-- Actual sharp central integral normalized with the B/s in (10),
with the explicit dual prefactor. The common correction from Z is not
mixed into this theorem, so it can also multiply the outside integral. -/
theorem sharpWinding_central_normalized_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {σ B s : ℝ}
    (P : CentralScales (Module.finrank ℝ E) σ B s)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L)
    (massL : theta L σ 0 ≤ 2) (dualMass : theta (integralDual L) σ 0 ≤ 2) :
    (peelRadius (Module.finrank ℝ E : ℝ) * (B / s)) *
        (∫ τ in centralWindow B s, windingJointMass L B s τ / theta L B 0) ≤
      (1 + 1 / ((Module.finrank ℝ E : ℝ) + 2) ^ 2) *
        (sharpMain (Module.finrank ℝ E : ℝ) + centralHighError (Module.finrank ℝ E : ℝ)) := by
  let H := (Module.finrank ℝ E : ℝ)
  let factor := 1 + 1 / (H + 2) ^ 2
  have lhsInt := (winding_ratio_integrable_unit L P.B_positive P.s_positive).mono_set P.window_subset
  have rhsContinuous : Continuous (fun τ => factor * sharpCentralKernel L σ ((B / s) * τ)) :=
    continuous_const.mul ((sharpCentralKernel_continuous L P.sigmaPositive P.sDefinition).comp
      (continuous_const.mul continuous_id))
  have rhsInt : IntegrableOn (fun τ => factor * sharpCentralKernel L σ ((B / s) * τ))
      (centralWindow B s) volume := rhsContinuous.integrableOn_Icc
  have integralLe :
      (∫ τ in centralWindow B s, windingJointMass L B s τ / theta L B 0) ≤
        (s / B) * factor * (∫ u : ℝ in (-1 : ℝ)..1, sharpCentralKernel L σ u) := by
    calc
      _ ≤ ∫ τ in centralWindow B s, factor * sharpCentralKernel L σ ((B / s) * τ) :=
        setIntegral_mono_on lhsInt rhsInt measurableSet_Icc
          (fun _ mem => sharpWinding_central_pointwise L P dualMass mem)
      _ = _ := by
        rw [integral_const_mul, central_interval_substitution _ P.B_positive P.s_positive]
        ring
  have cancel : (B / s) * (s / B) = 1 := by field_simp [P.B_positive.ne', P.s_positive.ne']
  have normalized :=
    (sharpCentral_integral_le L P.sigmaPositive P.sigmaCap P.rankLarge covolumeLower massL dualMass).2
  calc
    _ ≤ (peelRadius H * (B / s)) *
        ((s / B) * factor * (∫ u : ℝ in (-1 : ℝ)..1, sharpCentralKernel L σ u)) :=
      mul_le_mul_of_nonneg_left integralLe
        (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg P.B_positive.le P.s_positive.le))
    _ = factor * (peelRadius H * (∫ u : ℝ in (-1 : ℝ)..1, sharpCentralKernel L σ u)) := by
      calc
        _ = ((B / s) * (s / B)) * (factor *
            (peelRadius H * (∫ u : ℝ in (-1 : ℝ)..1, sharpCentralKernel L σ u))) := by ring
        _ = _ := by rw [cancel, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left normalized (by positivity)

end KiwiLean.R189.SharpCentralWinding
