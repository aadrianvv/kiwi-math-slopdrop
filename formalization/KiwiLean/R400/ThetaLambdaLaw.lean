module

public import KiwiLean.R400.ModularLogDerivative
public import KiwiLean.R400.GoldbergThetaDuplication
public import KiwiLean.R400.ThetaCusp

@[expose] public section

/-!
# The modular differential law for the theta-defined lambda

This supplies all ModularLambdaData fields for the theta ratio itself:
the alternating duplication gives the avoidance of 1, the ratio
avoids 0 by Jacobi's product, and the doubling/cusp calculation gives
the original derivative identity. If a covering map agrees with this
theta ratio on the upper half-plane, its exact data transfer locally.
No covering, deck-group, lift or winding theorem is asserted here.
-/
namespace KiwiLean.R400.ThetaLambdaLaw

open JacobiProduct JacobiGoldberg GoldbergThetaDuplication ThetaDoublingDerivative ThetaCusp
open StripAmplitude ModularLogDerivative Set Filter
open scoped Topology
noncomputable section

def thetaLambda (τ : ℂ) : ℂ := thetaSeries 2 τ ^ 4 / thetaSeries 1 τ ^ 4

theorem thetaLambdaData_of_doubling (data : DuplicationData (thetaSeries 1) (thetaSeries 2))
    (limit : DoublingLimit (thetaSeries 1) (thetaSeries 2)) : ModularLambdaData thetaLambda where
  avoids := fun τ inside => by
    obtain ⟨aNZ, bNZ, dNZ⟩ := data.nonzero τ inside
    have a4NZ := pow_ne_zero 4 aNZ
    refine ⟨div_ne_zero (pow_ne_zero 4 bNZ) a4NZ, ?_⟩
    intro h
    unfold thetaLambda at h
    have e := (div_eq_iff a4NZ).mp h
    rw [one_mul] at e
    exact dNZ (sub_eq_zero.mpr e.symm)
  ratio_cross_mul := fun τ inside => by
    unfold thetaLambda
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 4 (data.nonzero τ inside).1)]
  derivative := fun τ inside => by
    let A := thetaSeries 1
    let B := thetaSeries 2
    obtain ⟨aNZ, bNZ, dNZ⟩ := data.nonzero τ inside
    have a4NZ := pow_ne_zero 4 aNZ
    have f := data.diffA τ inside
    have g := data.diffB τ inside
    have diff : DifferentiableAt ℂ thetaLambda τ := (g.fun_pow 4).fun_div (f.fun_pow 4) a4NZ
    have lambdaNZ : thetaLambda τ ≠ 0 := div_ne_zero (pow_ne_zero 4 bNZ) a4NZ
    have logEq : logDeriv thetaLambda τ = 4 * (logDeriv B τ - logDeriv A τ) := by
      unfold thetaLambda
      rw [logDeriv_fun_div (f := fun z => thetaSeries 2 z ^ 4) (g := fun z => thetaSeries 1 z ^ 4)
        τ (pow_ne_zero 4 bNZ) a4NZ (g.fun_pow 4) (f.fun_pow 4),
        logDeriv_fun_pow f 4, logDeriv_fun_pow g 4]
      change (4 : ℂ) * logDeriv B τ - 4 * logDeriv A τ = _
      ring
    have normEq := normalizedRate_one_of_doublingLimit A B data limit inside
    have phaseNZ : Complex.I * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    have rateEq : 4 * (logDeriv B τ - logDeriv A τ) =
        Complex.I * (Real.pi : ℂ) * (A τ ^ 4 - B τ ^ 4) := by
      simpa only [one_mul] using (div_eq_iff (mul_ne_zero phaseNZ dNZ)).mp normEq
    have differenceEq : A τ ^ 4 - B τ ^ 4 = A τ ^ 4 * (1 - thetaLambda τ) := by
      change (thetaSeries 1 τ) ^ 4 - (thetaSeries 2 τ) ^ 4 =
        (thetaSeries 1 τ) ^ 4 * (1 - (thetaSeries 2 τ) ^ 4 / (thetaSeries 1 τ) ^ 4)
      rw [mul_sub, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ a4NZ]
    have identity : deriv thetaLambda τ =
        Complex.I * (Real.pi : ℂ) * A τ ^ 4 * thetaLambda τ * (1 - thetaLambda τ) := by
      calc
        _ = logDeriv thetaLambda τ * thetaLambda τ := by
          rw [logDeriv_apply, div_mul_cancel₀ _ lambdaNZ]
        _ = _ := by rw [logEq, rateEq, differenceEq]; ring
    simpa only [identity] using diff.hasDerivAt

theorem thetaLambdaData : ModularLambdaData thetaLambda :=
  thetaLambdaData_of_doubling actualDuplicationData actualDoublingLimit

theorem modularLambdaData_of_agrees_ratio (lambdaMap : ℂ → ℂ)
    (agrees : Set.EqOn lambdaMap thetaLambda upper) : ModularLambdaData lambdaMap where
  avoids := fun τ h => by rw [agrees h]; exact thetaLambdaData.avoids τ h
  ratio_cross_mul := fun τ h => by rw [agrees h]; exact thetaLambdaData.ratio_cross_mul τ h
  derivative := fun τ h => by
    have nearby : lambdaMap =ᶠ[𝓝 τ] thetaLambda := by
      filter_upwards [isOpen_upper.mem_nhds h] with z hz
      exact agrees hz
    rw [agrees h]
    exact (thetaLambdaData.derivative τ h).congr_of_eventuallyEq nearby

/-- The exact analytic pointwise estimate now only needs periodicity
and that the covering lambda map used earlier in the manuscript agrees
with the classical theta ratio on the upper half-plane. -/
theorem sourceD_pointwiseStrip_of_ratio (t : ℕ) (lambdaMap : ℂ → ℂ)
    (agrees : Set.EqOn lambdaMap thetaLambda upper) {ell : ℝ}
    (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5)
    (periodic : StripFourier.VerticallyPeriodic (sourceD t lambdaMap ell)) :
    StripFourier.PointwiseStripBound (sourceD t lambdaMap ell) :=
  sourceD_pointwiseStrip t lambdaMap (modularLambdaData_of_agrees_ratio lambdaMap agrees)
    nonneg value periodic

end
end KiwiLean.R400.ThetaLambdaLaw
