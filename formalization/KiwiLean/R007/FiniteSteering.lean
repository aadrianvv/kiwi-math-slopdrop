import KiwiLean.R007.NoiseVariance

/-! A bounded Cameron--Martin displacement of the *actual* finite white-noise
field dominates the two removed exponential profiles simultaneously, even
at the endpoints. The vector is a linear combination of the true finite
endpoint readouts, independently of the horizon. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real
open scoped RealInnerProductSpace
def finiteSteer (T:ℝ):Driving:=(6:ℝ) • (interior T 0 + interior T T)

theorem left_profile (T s:ℝ) (hs:s∈Icc 0 T):
    ⟪interior T s,interior T 0⟫=exp (-s/2)*((1+s-exp (-(T-s)))/2):=by
  rw [interior_gram T s 0 hs (left_mem_Icc.mpr (hs.1.trans hs.2))]
  simp only [covariance,zero_sub,abs_neg,abs_of_nonneg hs.1,add_zero,sub_zero]
  rw [show -(2*T-s)/2=-s/2+(-(T-s)) by ring,exp_add]
  ring

theorem right_profile (T s:ℝ) (hs:s∈Icc 0 T):
    ⟪interior T s,interior T T⟫=exp (-(T-s)/2)*((1+(T-s)-exp (-s))/2):=by
  rw [interior_gram T s T hs (right_mem_Icc.mpr (hs.1.trans hs.2))]
  simp only [covariance,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  rw [show -(s+T)/2=-(T-s)/2+(-s) by ring, exp_add,
    show -(2*T-s-T)/2=-(T-s)/2 by ring]
  ring

private theorem floor_gain {u v:ℝ}(p:0≤u)(q:0≤v)(h:1≤u+v):
    1/3≤1+u-exp (-v):=by
  by_cases H:1/2≤u
  · have E:exp (-v)≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr q)
    linarith
  · have V:1/2≤v:=by linarith
    have H':1+v≤exp v:=by simpa only [add_comm] using add_one_le_exp v
    have Z:=mul_le_mul_of_nonneg_right H' (exp_pos (-v)).le
    rw [←exp_add,add_neg_cancel,exp_zero] at Z
    have K:=mul_le_mul_of_nonneg_right V (exp_pos (-v)).le
    linarith

theorem finiteSteer_dominates {T s:ℝ} (hT:1≤T)(hs:s∈Icc 0 T):
    exp (-s/2)+exp (-(T-s)/2)≤⟪interior T s,finiteSteer T⟫:=by
  have a:=floor_gain hs.1 (sub_nonneg.mpr hs.2) (by linarith)
  have b:=floor_gain (sub_nonneg.mpr hs.2) hs.1 (by linarith)
  rw [finiteSteer,real_inner_smul_right,inner_add_right,left_profile T s hs,right_profile T s hs]
  nlinarith only [mul_le_mul_of_nonneg_left a (exp_pos (-s/2)).le,
    mul_le_mul_of_nonneg_left b (exp_pos (-(T-s)/2)).le]

theorem finiteSteer_norm {T:ℝ} (hT:0≤T):‖finiteSteer T‖≤12:=by
  have a:=left_profile T 0 (left_mem_Icc.mpr hT)
  have b:=right_profile T T (right_mem_Icc.mpr hT)
  simp only [real_inner_self_eq_norm_sq,neg_zero,zero_div,exp_zero,add_zero,sub_zero,sub_self,one_mul] at a b
  have a':‖interior T 0‖≤1:=by nlinarith [exp_pos (-T),norm_nonneg (interior T 0)]
  have b':‖interior T T‖≤1:=by nlinarith [exp_pos (-T),norm_nonneg (interior T T)]
  rw [finiteSteer,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤6)]
  linarith [norm_add_le (interior T 0) (interior T T)]

#print axioms finiteSteer_dominates
#print axioms finiteSteer_norm
end KiwiLean.R007.Gaussian
