import KiwiLean.R007.CuspKernel
import Mathlib.MeasureTheory.Group.IntegralConvolution

/-! Exact full-line covariance of the actual two-sided cusp kernel, with
no assumed Gaussian covariance or differentiability at zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real MeasureTheory Set

theorem cusp_integral_nonneg (t : ℝ) (ht : 0≤t) :
    (∫ x:ℝ, cusp x*cusp (x-t))=covariance t := by
  let f:ℝ→ℝ:=fun x=>cusp x*cusp (x-t)
  let a:ℝ:=(1/2)*exp (-t/2)
  let b:ℝ:=(1/2)*exp (t/2)
  have L : EqOn f (fun x=>a*exp x) (Iic 0) := fun _ hx=>cusp_left ht hx
  have C : EqOn f (fun _=>a) (Ioc 0 t) := fun _ hx=>cusp_middle hx.1.le hx.2
  have R : EqOn f (fun x=>b*exp (-x)) (Ioi t) := fun _ hx=>cusp_right ht hx.le
  have hl : IntegrableOn f (Iic 0) := IntegrableOn.congr_fun ((integrableOn_exp_Iic 0).const_mul a) L.symm measurableSet_Iic
  have hc : IntegrableOn f (Ioc 0 t) := IntegrableOn.congr_fun (integrableOn_const (C:=a) (by rw [Real.volume_Ioc];finiteness)) C.symm measurableSet_Ioc
  have hr : IntegrableOn f (Ioi t) := IntegrableOn.congr_fun ((integrableOn_exp_neg_Ioi t).const_mul b) R.symm measurableSet_Ioi
  have hp : IntegrableOn f (Ioi 0) := (Ioc_union_Ioi_eq_Ioi ht) ▸ hc.union hr
  have lb : (∫x in Iic 0, f x)=a := by rw [setIntegral_congr_fun measurableSet_Iic L,integral_const_mul,integral_exp_Iic_zero,mul_one]
  have cb : (∫x in Ioc 0 t, f x)=t*a := by
    rw [setIntegral_congr_fun measurableSet_Ioc C,setIntegral_const,Real.volume_real_Ioc_of_le ht,sub_zero,smul_eq_mul]
  have rb : (∫x in Ioi t, f x)=a := by
    rw [setIntegral_congr_fun measurableSet_Ioi R,integral_const_mul,integral_exp_neg_Ioi]
    change (1/2)*exp (t/2)*exp (-t)=(1/2)*exp (-t/2)
    rw [mul_assoc,←exp_add]
    congr 2
    ring
  change (∫x, f x)=_
  rw [←intervalIntegral.integral_Iic_add_Ioi hl hp,←Ioc_union_Ioi_eq_Ioi ht,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hc hr,lb,cb,rb]
  simp only [covariance,abs_of_nonneg ht,a]
  ring

theorem cusp_integral (t:ℝ) : (∫x:ℝ,cusp x*cusp (x-t))=covariance t := by
  rcases le_or_gt 0 t with ht|ht
  · exact cusp_integral_nonneg t ht
  · have H:=cusp_integral_nonneg (-t) (by linarith)
    rw [covariance_neg] at H
    rw [← H,←integral_neg_eq_self (f:=fun x:ℝ=>cusp x*cusp (x-t))]
    apply integral_congr_ae
    filter_upwards with x
    change cusp (-x)*cusp (-x-t)=cusp x*cusp (x-(-t))
    rw [cusp_neg,show -x-t=-(x-(-t)) by ring,cusp_neg]

/-- Covariance of two arbitrary translates in the white-noise representation. -/
theorem translates_integral (t u:ℝ) : (∫x:ℝ,cusp (x-t)*cusp (x-u))=covariance (u-t) := by
  calc
    _ = ∫x:ℝ, (fun y=>cusp y*cusp (y-(u-t))) (x-t) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [show x-t-(u-t)=x-u by ring]
    _ = ∫x:ℝ, cusp x*cusp (x-(u-t)) := integral_sub_right_eq_self (μ:=volume) (fun y:ℝ=>cusp y*cusp (y-(u-t))) t
    _ = _ := cusp_integral (u-t)

theorem cusp_energy : (∫x:ℝ, cusp x^2)=1 := by
  simpa [pow_two,covariance] using cusp_integral (0:ℝ)

#print axioms cusp_integral_nonneg
#print axioms translates_integral
#print axioms cusp_energy
end KiwiLean.R007.Gaussian
