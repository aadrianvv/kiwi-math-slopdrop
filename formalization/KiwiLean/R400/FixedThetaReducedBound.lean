import KiwiLean.R400.FixedThetaSmallNome
import Mathlib.NumberTheory.Modular
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A 5.5 target bound on the actual modular fundamental domain

Only the rounded constant 11/2 is needed by the fixed-count proof.
The nome satisfies q≤.07 and xq≤.189 for x=π Im τ≥2.7. The square
theta fourth powers cost at most x+1.89; the two relevant moduli
lose at most log 32 from x. Their sum is strictly less than 5.5.
The pronic theta fourth power costs only 17xq.
-/

namespace KiwiLean.R400.FixedThetaReducedBound

open Set Complex UpperHalfPlane
open JacobiProduct StripAmplitude ThetaLambdaLaw ThetaLambdaTransforms GoldbergThetaDuplication
open FixedThetaSmallNome
noncomputable section

def scaledHeight (τ : ℂ) : ℝ := Real.pi*τ.im

private theorem radius_eq_exp (τ : ℂ) : radius τ=Real.exp (-scaledHeight τ) := by
  rw [radius,scaledHeight,neg_mul]

private theorem log100over7_upper : Real.log (100/7) < 27/10 := by
  have e : Real.log (100/7) = 4*Real.log 2+Real.log (25/28) := by
    conv_lhs => rw [show (100/7:ℝ)=2^4*(25/28) by norm_num]
    rw [Real.log_mul (by norm_num : (2:ℝ)^4 ≠ 0) (by norm_num), Real.log_pow]
    norm_num
  rw [e]
  linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<25/28)]

private theorem expNeg27_lt : Real.exp (-(27/10:ℝ)) < 7/100 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<7/100)).1
  rw [← show (100/7:ℝ)⁻¹=7/100 by norm_num, Real.log_inv]
  linarith [log100over7_upper]

private theorem expoScaled_antitone :
    AntitoneOn (fun x : ℝ => x*Real.exp (-x)) (Ici (1:ℝ)) := by
  have d (x : ℝ) : HasDerivAt (fun y : ℝ => y*Real.exp (-y))
      (Real.exp (-x)*(1-x)) x := by
    have p := (hasDerivAt_id x).mul (hasDerivAt_id x).neg.exp
    apply p.congr_deriv
    change 1*Real.exp (-x)+x*(Real.exp (-x)*(-1)) = _
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x hx => (d x).continuousAt.continuousWithinAt)
    (fun x hx => (d x).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx' : 1≤x := interior_subset hx
  rw [(d x).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr hx')

theorem reduced_height {τ : ℍ} (reduced : τ ∈ ModularGroup.fd) :
    (27/10:ℝ) ≤ scaledHeight (τ:ℂ) := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd reduced
  have yLower : (173/200:ℝ) ≤ τ.im := by
    by_contra! n
    have y2 := pow_lt_pow_left₀ n τ.im_pos.le (by decide : (2:ℕ) ≠ 0)
    linarith
  have p := mul_le_mul Real.pi_gt_d2.le yLower (by norm_num) Real.pi_pos.le
  change (27/10:ℝ) ≤ Real.pi*τ.im
  linarith

theorem nome_height_bounds {τ : ℂ} (high : (27/10:ℝ)≤scaledHeight τ) :
    radius τ≤7/100 ∧ scaledHeight τ*radius τ≤189/1000 := by
  have e := radius_eq_exp τ
  have at27 : (27/10:ℝ)∈Ici 1 := by norm_num
  have atx : scaledHeight τ∈Ici (1:ℝ) := by change 1≤scaledHeight τ; linarith
  constructor
  · rw [e]
    exact (Real.exp_le_exp.2 (neg_le_neg high)).trans expNeg27_lt.le
  · rw [e]
    have m := expoScaled_antitone at27 atx high
    have a := mul_le_mul_of_nonneg_left expNeg27_lt.le (by norm_num : (0:ℝ)≤27/10)
    linarith

def thetaOdds (τ : ℂ) : ℂ := thetaLambda τ/(thetaLambda τ-1)

theorem thetaLambda_norm_le_32nome {τ : ℂ} (small : radius τ≤7/100) :
    ‖thetaLambda τ‖ ≤ 32*radius τ := by
  rw [thetaLambda,norm_div,norm_pow,norm_pow]
  have low := (thetaThree_fourth_bounds small).1
  apply (div_le_iff₀ ((by norm_num : (0:ℝ)<17/32).trans_le low)).2
  calc
    _ ≤ 17*radius τ := thetaTwo_fourth_upper small
    _ = (32*radius τ)*(17/32) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by unfold radius; positivity)

theorem thetaOdds_norm_le_32nome {τ : ℂ} (inside : τ∈upper) (small : radius τ≤7/100) :
    ‖thetaOdds τ‖ ≤ 32*radius τ := by
  have thirdNZ := pow_ne_zero 4 (thetaSeries_nonzero 1 inside)
  have fourthNZ := pow_ne_zero 4 (thetaSeries_nonzero 1 (T_upper inside))
  have actual : thetaOdds τ = -(thetaSeries 2 τ)^4/(thetaSeries 1 (T τ))^4 := by
    have e := thetaLambda_T inside
    change thetaLambda τ/(thetaLambda τ-1) = _
    rw [← e,thetaLambda,thetaTwo_T inside,mul_pow]
    have phase : Complex.exp (((Real.pi:ℂ)*Complex.I)/4)^4 = -1 := by
      rw [← Complex.exp_nat_mul]
      have harg : ((4:ℕ):ℂ)*((Real.pi:ℂ)*Complex.I/4)=(Real.pi:ℂ)*Complex.I := by
        norm_num
        ring
      rw [harg,Complex.exp_pi_mul_I]
    rw [phase,neg_one_mul]
  rw [actual,norm_div,norm_neg,norm_pow,norm_pow]
  have low := (thetaFour_fourth_bounds small).1
  apply (div_le_iff₀ ((by norm_num : (0:ℝ)<17/32).trans_le low)).2
  calc
    _ ≤ 17*radius τ := thetaTwo_fourth_upper small
    _ = (32*radius τ)*(17/32) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by unfold radius; positivity)

private theorem height_le_log_loss {τ : ℂ} {v : ℝ}
    (pos : 0<v) (small : v≤32*radius τ) :
    scaledHeight τ≤5*Real.log 2+|Real.log v| := by
  have m := Real.log_le_log pos small
  have log32 : Real.log 32=5*Real.log 2 := by rw [show (32:ℝ)=2^5 by norm_num,Real.log_pow]; norm_num
  rw [radius_eq_exp τ] at m
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp,log32] at m
  linarith [(abs_le.1 (le_rfl : |Real.log v|≤|Real.log v|)).1]

private theorem common_quartic_cost {τ : ℂ} {M : ℝ}
    (high : (27/10:ℝ)≤scaledHeight τ) (cap : M≤1+10*radius τ) :
    scaledHeight τ*M≤scaledHeight τ+189/100 := by
  have pos : 0≤scaledHeight τ := by linarith
  have raw := mul_le_mul_of_nonneg_left cap pos
  have h := (nome_height_bounds high).2
  nlinarith

structure ReducedEnvelope (τ : ℂ) : Prop where
  thetaThree : scaledHeight τ*‖thetaSeries 1 τ‖^4 ≤ 11/2+|Real.log ‖thetaOdds τ‖|
  thetaFour : scaledHeight τ*‖thetaSeries 1 (T τ)‖^4 ≤ 11/2+|Real.log ‖thetaLambda τ‖|
  thetaTwo : scaledHeight τ*‖thetaSeries 2 τ‖^4 ≤ 11/2

theorem reduced_envelope {τ : ℂ} (inside : τ∈upper) (high : (27/10:ℝ)≤scaledHeight τ) :
    ReducedEnvelope τ := by
  have small := (nome_height_bounds high).1
  have A := (thetaThree_fourth_bounds small).2
  have B := (thetaFour_fourth_bounds small).2
  have vNZ := (thetaLambdaData.avoids τ inside).1
  have oddNZ : thetaOdds τ ≠ 0 := div_ne_zero vNZ
    (sub_ne_zero.mpr (thetaLambdaData.avoids τ inside).2)
  have qA := height_le_log_loss (norm_pos_iff.mpr oddNZ) (thetaOdds_norm_le_32nome inside small)
  have qB := height_le_log_loss (norm_pos_iff.mpr vNZ) (thetaLambda_norm_le_32nome small)
  have mA := common_quartic_cost high A
  have mB := common_quartic_cost high B
  refine ⟨by linarith [Real.log_two_lt_d9],by linarith [Real.log_two_lt_d9],?_⟩
  have h := mul_le_mul_of_nonneg_left (thetaTwo_fourth_upper small)
    (by linarith : 0≤scaledHeight τ)
  nlinarith [(nome_height_bounds high).2]

end
end KiwiLean.R400.FixedThetaReducedBound
