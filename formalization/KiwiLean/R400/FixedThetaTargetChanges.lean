import KiwiLean.R400.FixedThetaReducedBound
import KiwiLean.R400.LambdaFiniteSymmetries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The six exact target changes at a reduced theta point

The logarithmic derivative cost of the three nonreciprocal target
coordinates is respectively x|θ₄|⁴, x|θ₂|⁴ and x|θ₃|⁴, where
x=π Im τ. Reciprocation preserves both the derivative ratio and
the absolute log modulus. Thus the actual R400 target table is
controlled by the three reduced envelopes.
-/

namespace KiwiLean.R400.FixedThetaTargetChanges

open Set Filter Complex
open scoped Topology
open JacobiProduct StripAmplitude ThetaLambdaLaw ThetaLambdaTransforms GoldbergThetaDuplication
open LambdaFiniteSymmetries FixedThetaReducedBound
noncomputable section

def RoundedGood (F : ℂ → ℂ) (τ : ℂ) : Prop :=
  ‖deriv F τ‖*τ.im ≤ ‖F τ‖*(11/2+|Real.log ‖F τ‖|)

private theorem good_congr {F G : ℂ → ℂ} {τ : ℂ}
    (e : F =ᶠ[nhds τ] G) (h : RoundedGood F τ) : RoundedGood G τ := by
  unfold RoundedGood at h ⊢
  rwa [← e.deriv_eq, ← e.eq_of_nhds]

private theorem good_reciprocal {F : ℂ → ℂ} {τ : ℂ}
    (d : DifferentiableAt ℂ F τ) (nz : F τ ≠ 0) (h : RoundedGood F τ) :
    RoundedGood (fun z => (F z)⁻¹) τ := by
  have n : 0<‖F τ‖ := norm_pos_iff.mpr nz
  have df : deriv (fun z => (F z)⁻¹) τ = -deriv F τ/(F τ)^2 := (d.hasDerivAt.inv nz).deriv
  unfold RoundedGood at h ⊢
  rw [df,norm_div,norm_neg,norm_pow,norm_inv,Real.log_inv,abs_neg]
  calc
    _ = (‖deriv F τ‖*τ.im)/‖F τ‖^2 := by ring
    _ ≤ (‖F τ‖*(11/2+|Real.log ‖F τ‖|))/‖F τ‖^2 :=
      div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by field_simp [n.ne']

private theorem lambda_scale {τ : ℂ} (inside : τ∈upper) :
    (thetaSeries 1 τ)^4*thetaLambda τ = (thetaSeries 2 τ)^4 := by
  rw [thetaLambda,mul_comm,div_mul_cancel₀ _ (pow_ne_zero 4 (thetaSeries_nonzero 1 inside))]

private theorem one_sub_lambda {τ : ℂ} (inside : τ∈upper) :
    (thetaSeries 1 τ)^4*(1-thetaLambda τ) = (thetaSeries 1 (T τ))^4 := by
  rw [mul_sub,mul_one,lambda_scale inside]
  exact thetaQuartic_difference inside

private theorem theta_deriv_norm {τ : ℂ} (inside : τ∈upper) :
    ‖deriv thetaLambda τ‖ =
      Real.pi*‖thetaSeries 1 τ‖^4*‖thetaLambda τ‖*‖1-thetaLambda τ‖ := by
  rw [(thetaLambdaData.derivative τ inside).deriv,norm_mul,norm_mul,norm_mul,norm_mul,
    Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,one_mul,norm_pow]

private theorem lambda_good {τ : ℂ} (inside : τ∈upper) (e : ReducedEnvelope τ) :
    RoundedGood thetaLambda τ := by
  unfold RoundedGood
  rw [theta_deriv_norm inside]
  have f := congrArg norm (one_sub_lambda inside)
  simp only [norm_mul,norm_pow] at f
  have eq : Real.pi*‖thetaSeries 1 τ‖^4*‖thetaLambda τ‖*‖1-thetaLambda τ‖*τ.im =
      ‖thetaLambda τ‖*(scaledHeight τ*‖thetaSeries 1 (T τ)‖^4) := by
    rw [← f]
    unfold scaledHeight
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left e.thetaFour (norm_nonneg _)

private theorem one_sub_good {τ : ℂ} (inside : τ∈upper) (e : ReducedEnvelope τ) :
    RoundedGood (fun z => 1-thetaLambda z) τ := by
  unfold RoundedGood
  have d := ((thetaLambdaData.derivative τ inside).differentiableAt.hasDerivAt.const_sub 1).deriv
  rw [d,norm_neg,theta_deriv_norm inside]
  have f := congrArg norm (lambda_scale inside)
  simp only [norm_mul,norm_pow] at f
  have eq : Real.pi*‖thetaSeries 1 τ‖^4*‖thetaLambda τ‖*‖1-thetaLambda τ‖*τ.im =
      ‖1-thetaLambda τ‖*(scaledHeight τ*‖thetaSeries 2 τ‖^4) := by
    rw [← f]
    unfold scaledHeight
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left (e.thetaTwo.trans (le_add_of_nonneg_right (abs_nonneg _))) (norm_nonneg _)

private theorem odds_good {τ : ℂ} (inside : τ∈upper) (e : ReducedEnvelope τ) :
    RoundedGood thetaOdds τ := by
  have p := (thetaLambdaData.avoids τ inside).2
  have d := (thetaLambdaData.derivative τ inside).differentiableAt.hasDerivAt
  have od : HasDerivAt thetaOdds (-deriv thetaLambda τ/(thetaLambda τ-1)^2) τ := by
    have divD : HasDerivAt thetaOdds _ τ := d.div (d.sub_const 1) (sub_ne_zero.mpr p)
    apply divD.congr_deriv
    ring
  unfold RoundedGood
  rw [od.deriv,norm_div,norm_neg,norm_pow,theta_deriv_norm inside]
  have fn : ‖thetaLambda τ-1‖=‖1-thetaLambda τ‖ := norm_sub_rev _ _
  have nz := norm_ne_zero_iff.2 (sub_ne_zero.mpr p)
  rw [fn] at nz ⊢
  have identity : (Real.pi*‖thetaSeries 1 τ‖^4*‖thetaLambda τ‖*‖1-thetaLambda τ‖) /
      ‖1-thetaLambda τ‖^2*τ.im = ‖thetaOdds τ‖*(scaledHeight τ*‖thetaSeries 1 τ‖^4) := by
    rw [thetaOdds,norm_div,fn]
    unfold scaledHeight
    field_simp [nz]
  rw [identity]
  exact mul_le_mul_of_nonneg_left e.thetaThree (norm_nonneg _)

/-- All six actual anharmonic transforms are bounded on a reduced
upper point. The derivative is of the full transformed lambda. -/
theorem target_change_good {τ : ℂ} (inside : τ∈upper) (e : ReducedEnvelope τ) (i : Fin 6) :
    RoundedGood (fun z => targetSym i (thetaLambda z)) τ := by
  classical
  have avoid := thetaLambdaData.avoids τ inside
  have analytic := (thetaLambdaData.derivative τ inside).differentiableAt
  fin_cases i
  · exact lambda_good inside e
  · exact one_sub_good inside e
  · exact odds_good inside e
  · have dOdds : DifferentiableAt ℂ thetaOdds τ :=
      analytic.div (analytic.sub_const 1) (sub_ne_zero.mpr avoid.2)
    have nzOdds : thetaOdds τ≠0 := div_ne_zero avoid.1 (sub_ne_zero.mpr avoid.2)
    have good := good_reciprocal dOdds nzOdds (odds_good inside e)
    have eq : (fun z => (thetaOdds z)⁻¹) =ᶠ[nhds τ]
        (fun z => targetSym (3:Fin 6) (thetaLambda z)) := by
      filter_upwards with z
      change (thetaLambda z/(thetaLambda z-1))⁻¹=(thetaLambda z-1)/thetaLambda z
      rw [inv_div]
    exact good_congr eq good
  · have dOne : DifferentiableAt ℂ (fun z => 1-thetaLambda z) τ := analytic.const_sub _
    have nzOne : 1-thetaLambda τ≠0 := sub_ne_zero.mpr avoid.2.symm
    have good := good_reciprocal dOne nzOne (one_sub_good inside e)
    change RoundedGood (fun z => 1/(1-thetaLambda z)) τ
    simpa only [one_div] using good
  · have good := good_reciprocal analytic avoid.1 (lambda_good inside e)
    change RoundedGood (fun z => 1/thetaLambda z) τ
    simpa only [one_div] using good

end
end KiwiLean.R400.FixedThetaTargetChanges
