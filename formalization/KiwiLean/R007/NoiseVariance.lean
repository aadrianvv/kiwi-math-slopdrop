import KiwiLean.R007.WhiteLoads

/-! Exact variances of the two removed Gaussian noises and the finite
field, using integrals over their real supports (not symbolic covariance
parameters). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real
open scoped RealInnerProductSpace

theorem restricted_inner (S:Set ℝ) (hS:MeasurableSet S) (s t:ℝ) :
    ⟪localLoad S hS s,localLoad S hS t⟫=∫x in S,cusp (x-s)*cusp (x-t) := by
  rw [L2.inner_def,←integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [localLoad_ae S hS s,localLoad_ae S hS t] with x hx hy
  rw [hx,hy,Real.inner_apply]
  by_cases h:x∈S
  · simp [h]
  · simp [h]

theorem interior_gram (T s t:ℝ) (hs:s∈Icc 0 T)(ht:t∈Icc 0 T) :
    ⟪interior T s,interior T t⟫=covariance (t-s) -
      (1/2)*exp (-(s+t)/2) - (1/2)*exp (-(2*T-s-t)/2) :=
  (restricted_inner _ _ s t).trans (truncated_gram _ _ _ hs ht)

theorem begin_energy : ⟪beginNoise,beginNoise⟫=1/2 := by
  rw [beginNoise,restricted_inner]
  have E : EqOn (fun x:ℝ=>cusp (x-0)*cusp (x-0)) (fun x=>(1/2)*exp x) (Iic 0) := by
    intro x hx
    simpa using cusp_left (t:=0) (by norm_num) hx
  rw [setIntegral_congr_fun measurableSet_Iic E,integral_const_mul,integral_exp_Iic_zero,mul_one]

theorem end_energy (T:ℝ) : ⟪endNoise T,endNoise T⟫=1/2 := by
  rw [endNoise,restricted_inner]
  have E : EqOn (fun x:ℝ=>cusp (x-T)*cusp (x-T))
      (fun x=>((1/2)*exp T)*exp (-x)) (Ioi T) := by
    intro x hx
    change cusp (x-T)*cusp (x-T)=(1/2)*exp T*exp (-x)
    rw [cusp_product,abs_of_nonneg (sub_nonneg.mpr hx.le),mul_assoc,←exp_add]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi E,integral_const_mul,integral_exp_neg_Ioi,mul_assoc,←exp_add,add_neg_cancel,exp_zero,mul_one]

#print axioms restricted_inner
#print axioms interior_gram
#print axioms begin_energy
#print axioms end_energy
end KiwiLean.R007.Gaussian
