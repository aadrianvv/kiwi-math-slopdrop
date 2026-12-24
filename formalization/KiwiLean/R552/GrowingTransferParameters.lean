import KiwiLean.R552.PolynomialArcBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Uniform scalar parameters for the growing-defect transfer -/

set_option autoImplicit false

open Set Finset Filter Polynomial
open scoped BigOperators Classical Topology
noncomputable section
namespace KiwiLean.R552

def transferCentralConstant : ℝ := Real.exp (-1)/6

def transferVacancyConstant : ℝ := 3+(Real.log 2)⁻¹

def transferGaussianConstant : ℝ := 1/(72*Real.pi^2)

def transferVarianceConstant : ℝ := (Real.log (4/3))^2/(48*72)

theorem transferCentralConstant_pos : 0 < transferCentralConstant := by
  dsimp [transferCentralConstant]
  positivity

theorem transferVacancyConstant_pos : 0 < transferVacancyConstant := by
  have H := Real.log_pos (by norm_num : (1:ℝ)<2)
  dsimp [transferVacancyConstant]
  positivity

theorem transferGaussianConstant_pos : 0 < transferGaussianConstant := by
  dsimp [transferGaussianConstant]
  positivity

theorem transferVarianceConstant_pos : 0 < transferVarianceConstant := by
  have H := Real.log_pos (by norm_num : (1:ℝ)<4/3)
  dsimp [transferVarianceConstant]
  positivity

def transferRadius (t : ℝ) : ℝ := 1/t^24

def transferCutoff (t : ℝ) : ℕ := ⌈t⌉₊

def transferError (t : ℝ) : ℝ := 5000/t^16

def transferTail (t : ℝ) : ℝ := 2*Real.exp (-transferGaussianConstant*t^16)

def transferRemainder (t : ℝ) : ℝ :=
  2*transferVacancyConstant*t^64*(1/2:ℝ)^(transferCutoff t+1)

structure AdmissibleTransfer (A : ℕ) (t : ℝ) : Prop where
  one_le : 1 ≤ t
  radius_le : transferRadius t ≤ min (1/4) Real.pi
  poly_scale : 2*polynomialArcScale (transferCutoff t)*transferRadius t ≤ 1/2
  exp_small : Real.exp (-t) < transferCentralConstant/t^32
  variance_large : 1 < transferVarianceConstant*t^63
  remainder_small : transferRemainder t ≤ 1/t^(A+16)
  exp_arg_small : t*transferError t ≤ 1
  inner_small : 4*transferRadius t*transferError t ≤
      (Real.pi*transferCentralConstant/2)/t^32
  outer_small : transferTail t ≤ transferCentralConstant/(8*t^(A+33))

private theorem transferPolyscale_le {t : ℝ} (ht : 1 ≤ t) :
    polynomialArcScale (transferCutoff t) ≤ 216*t^3 := by
  have ht₀ : 0 ≤ t := by linarith only [ht]
  have H : ((transferCutoff t:ℕ):ℝ) < t+1 := Nat.ceil_lt_add_one ht₀
  have H' : (transferCutoff t:ℝ)+1 ≤ 3*t := by linarith only [H,ht]
  unfold polynomialArcScale
  have H'' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) H' 3)
    (by norm_num : (0:ℝ)≤8)
  convert H'' using 1
  ring

theorem transferError_controls {t : ℝ} (ht : 1 ≤ t) :
    8*polynomialArcScale (transferCutoff t)*transferRadius t+1/t^16 ≤ transferError t := by
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (transferPolyscale_le ht) (by norm_num : (0:ℝ)≤8))
    (by dsimp [transferRadius]; positivity : 0 ≤ transferRadius t)
  have ht₀ : 0 < t := by linarith only [ht]
  unfold transferError transferRadius at *
  apply (le_div_iff₀ (by positivity : 0<t^16)).mpr
  have hP : 1 ≤ t^5 := one_le_pow₀ ht
  have hE : 8*(216*t^3)*(1/t^24)*t^16 = 1728/t^5 := by
    field_simp [ht₀.ne']
    norm_num
  have h' := mul_le_mul_of_nonneg_right h (by positivity : 0≤t^16)
  rw [hE] at h'
  have h'' : 1728/t^5 ≤ (1728:ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith only [hP])
  rw [add_mul,div_mul_cancel₀ _ (pow_pos ht₀ _).ne']
  linarith only [h',h'']

private theorem eventually_pow_bound (N : ℕ) (hN : 0 < N) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C < t^N :=
  (tendsto_pow_atTop hN.ne').eventually_gt_atTop C

private theorem eventually_exp_poly_bound (N : ℕ) {c B : ℝ} (hc : 0 < c) (hB : 0 < B) :
    ∀ᶠ t : ℝ in atTop, Real.exp (-c*t) < B/t^N := by
  have T : Tendsto (fun t : ℝ => t^N*Real.exp (-c*t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N:ℝ) c hc
  filter_upwards [T.eventually (Iio_mem_nhds hB),eventually_ge_atTop (1:ℝ)] with t ht ht'
  apply (lt_div_iff₀ (by positivity : 0<t^N)).mpr
  simpa only [Set.mem_Iio,mul_comm] using ht

private theorem transferRemainder_le_exp {t : ℝ} (ht : 1 ≤ t) :
    transferRemainder t ≤ 2*transferVacancyConstant*t^64*Real.exp (-(Real.log 2)*t) := by
  unfold transferRemainder
  apply mul_le_mul_of_nonneg_left _ (by have := transferVacancyConstant_pos; positivity)
  have h : t ≤ (transferCutoff t:ℝ)+1 := (Nat.le_ceil t).trans (le_add_of_nonneg_right (by norm_num))
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [show (1/2:ℝ)=Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num),one_div],
    ← Real.exp_nat_mul,Nat.cast_succ]
  exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h hlog.le])

theorem eventually_admissibleTransfer (A : ℕ) : ∀ᶠ t : ℝ in atTop, AdmissibleTransfer A t := by
  have hπ := Real.pi_pos
  have hc := transferCentralConstant_pos
  have hVac := transferVacancyConstant_pos
  have hGauss := transferGaussianConstant_pos
  have hVar := transferVarianceConstant_pos
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_pow_bound 24 (by norm_num) (max 4 Real.pi⁻¹),
    eventually_pow_bound 21 (by norm_num) 864,
    eventually_exp_poly_bound 32 (c := 1) (by norm_num) hc,
    eventually_pow_bound 63 (by norm_num) transferVarianceConstant⁻¹,
    eventually_exp_poly_bound (64+(A+16)) hlog (B := (2*transferVacancyConstant)⁻¹) (by positivity),
    eventually_pow_bound 15 (by norm_num) 5000,
    eventually_pow_bound 8 (by norm_num) (20000/(Real.pi*transferCentralConstant/2)),
    eventually_exp_poly_bound (A+33) hGauss (B := transferCentralConstant/16) (by positivity)]
      with t ht hR hK hBig hVar' hRem hExp hIn hOut
  have ht₀ : 0 < t := by linarith only [ht]
  refine ⟨ht,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [transferRadius,le_min_iff]
    refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,(div_le_iff₀ (by positivity)).mpr ?_⟩
    · have h := (le_max_left (4:ℝ) Real.pi⁻¹).trans hR.le
      linarith only [h]
    · have h := (le_max_right (4:ℝ) Real.pi⁻¹).trans hR.le
      have h' := (div_le_iff₀ hπ).mp (by simpa only [one_div] using h : 1/Real.pi ≤ t^24)
      simpa only [mul_comm] using h'
  · calc
      _ ≤ 2*(216*t^3)*transferRadius t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (transferPolyscale_le ht) (by norm_num))
          (by dsimp [transferRadius]; positivity)
      _ = 432/t^21 :=
        by unfold transferRadius; field_simp [ht₀.ne']; norm_num
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by linarith only [hK])
  · simpa only [neg_one_mul] using hBig
  · have H := (div_lt_iff₀ hVar).mp (by simpa only [one_div] using hVar' : 1/transferVarianceConstant < t^63)
    simpa only [mul_comm] using H
  · refine (transferRemainder_le_exp ht).trans ?_
    have H := mul_le_mul_of_nonneg_left hRem.le (by positivity : 0 ≤ 2*transferVacancyConstant*t^64)
    apply H.trans_eq
    rw [pow_add]
    field_simp [hVac.ne',ht₀.ne']
  · unfold transferError
    apply le_of_mul_le_mul_right _ (show 0<t^15 by positivity)
    have H : t*(5000/t^16)*t^15 = 5000 := by field_simp [ht₀.ne']
    rw [H,one_mul]
    exact hExp.le
  · suffices H : 4*transferRadius t*transferError t =
      (20000/t^8)/t^32 by
      rw [H]
      exact div_le_div_of_nonneg_right
        ((div_le_iff₀ (by positivity)).mpr (by
          have HH := (div_le_iff₀ (by positivity : 0<Real.pi*transferCentralConstant/2)).mp hIn.le
          simpa only [mul_comm] using HH)) (by positivity)
    unfold transferRadius transferError
    field_simp [ht₀.ne']
    ring
  · have Ht : t ≤ t^16 := by
      have HP : 1 ≤ t^15 := one_le_pow₀ ht
      rw [show (16:ℕ)=15+1 by norm_num,pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right HP ht₀.le]
    have Hexp : Real.exp (-transferGaussianConstant*t^16) ≤ Real.exp (-transferGaussianConstant*t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left Ht (neg_nonpos.mpr hGauss.le))
    dsimp [transferTail]
    have H := mul_le_mul_of_nonneg_left (Hexp.trans hOut.le) (by norm_num : (0:ℝ)≤2)
    convert H using 1
    ring

#print axioms eventually_admissibleTransfer

end KiwiLean.R552

