import KiwiLean.R007.CuspCovariance

/-! The finite logarithmic interval covariance is the full covariance
minus two explicit rank-one endpoint terms, each with variance one half.
This identifies the true missing noise when applying a killed Markov
transition to the stationary realization. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real MeasureTheory Set

theorem before_factor {s x:ℝ} (hs:0≤s) (hx:x≤0) :
    cusp (x-s)=exp (-s/2)*cusp x := by
  simp only [cusp,abs_of_nonpos hx,abs_of_nonpos (by linarith : x-s≤0),neg_neg]
  rw [←mul_div_assoc,←exp_add]
  congr 2
  ring

theorem after_factor {T s x:ℝ} (hs:s≤T) (hx:T≤x) :
    cusp (x-s)=exp (-(T-s)/2)*cusp (x-T) := by
  simp only [cusp,abs_of_nonneg (by linarith : 0≤x-s),abs_of_nonneg (sub_nonneg.mpr hx)]
  rw [←mul_div_assoc,←exp_add]
  congr 2
  ring

private theorem left_pair {s t x:ℝ} (hs:0≤s) (ht:0≤t) (hx:x≤0) :
    cusp (x-s)*cusp (x-t)=((1/2)*exp (-(s+t)/2))*exp x := by
  rw [cusp_product,abs_of_nonpos (by linarith : x-s≤0),abs_of_nonpos (by linarith : x-t≤0),mul_assoc,←exp_add]
  congr 2
  ring
private theorem right_pair {s t T x:ℝ} (hs:s≤T) (ht:t≤T) (hx:T≤x) :
    cusp (x-s)*cusp (x-t)=((1/2)*exp ((s+t)/2))*exp (-x) := by
  rw [cusp_product,abs_of_nonneg (by linarith : 0≤x-s),abs_of_nonneg (by linarith : 0≤x-t),mul_assoc,←exp_add]
  congr 2
  ring

theorem truncated_gram (T s t:ℝ) (hs:s∈Icc 0 T)(ht:t∈Icc 0 T) :
    (∫ x in Ioc 0 T, cusp (x-s)*cusp (x-t)) =
      covariance (t-s) - (1/2)*exp (-(s+t)/2) - (1/2)*exp (-(2*T-s-t)/2) := by
  let f:ℝ→ℝ:=fun x=>cusp (x-s)*cusp (x-t)
  let a:ℝ:=(1/2)*exp (-(s+t)/2)
  let b:ℝ:=(1/2)*exp ((s+t)/2)
  have L : EqOn f (fun x=>a*exp x) (Iic 0) := fun _ hx=>left_pair hs.1 ht.1 hx
  have R : EqOn f (fun x=>b*exp (-x)) (Ioi T) := fun _ hx=>right_pair hs.2 ht.2 hx.le
  have hl : IntegrableOn f (Iic 0) := IntegrableOn.congr_fun ((integrableOn_exp_Iic 0).const_mul a) L.symm measurableSet_Iic
  have hr : IntegrableOn f (Ioi T) := IntegrableOn.congr_fun ((integrableOn_exp_neg_Ioi T).const_mul b) R.symm measurableSet_Ioi
  have con : Continuous f := (cusp_continuous.comp (continuous_id.sub continuous_const)).mul
    (cusp_continuous.comp (continuous_id.sub continuous_const))
  have hc : IntegrableOn f (Ioc 0 T) := con.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hp : IntegrableOn f (Ioi 0) := (Ioc_union_Ioi_eq_Ioi (hs.1.trans hs.2)) ▸ hc.union hr
  have lb : (∫x in Iic 0, f x)=a := by rw [setIntegral_congr_fun measurableSet_Iic L,integral_const_mul,integral_exp_Iic_zero,mul_one]
  have rb : (∫x in Ioi T, f x)=(1/2)*exp (-(2*T-s-t)/2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi R,integral_const_mul,integral_exp_neg_Ioi]
    change (1/2)*exp ((s+t)/2)*exp (-T)=_
    rw [mul_assoc,←exp_add]
    congr 2
    ring
  have whole : (∫x, f x)=covariance (t-s) := translates_integral s t
  rw [←intervalIntegral.integral_Iic_add_Ioi hl hp,←Ioc_union_Ioi_eq_Ioi (hs.1.trans hs.2),setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hc hr,lb,rb] at whole
  change (∫x in Ioc 0 T, f x)=covariance (t-s)-a-_
  linarith

#print axioms before_factor
#print axioms after_factor
#print axioms truncated_gram
end KiwiLean.R007.Gaussian
