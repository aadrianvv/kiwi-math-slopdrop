import KiwiLean.R007.CuspKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Recover local white increments without dividing by the probability of a rare event.
This deterministic integral identity includes the endpoints: the chosen value of the
velocity at its jump gives precisely `(a,b]`. Both exponential pin modes are annihilated. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Real MeasureTheory

def cuspVelocity (x : ℝ) : ℝ := if 0<x then cusp x else -cusp x
private def cuspPrimitive (x : ℝ) : ℝ := if 0<x then 4*cusp 0-2*cusp x else 2*cusp x

private theorem low_integral {u v : ℝ} (huv : u≤v) (hv : v≤0) :
    (∫ x in u..v,cusp x) = 2*cusp v-2*cusp u := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=fun z : ℝ => 2*cusp z) huv
    (continuous_const.mul cusp_continuous).continuousOn _ (cusp_continuous.intervalIntegrable _ _)
  intro x hx
  convert (cusp_negative_derivative (hx.2.trans_le hv)).const_mul 2 using 1;ring

private theorem high_integral {u v : ℝ} (huv : u≤v) (hu : 0≤u) :
    (∫ x in u..v,cusp x) = (-2)*cusp v-(-2)*cusp u := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=fun z : ℝ => (-2)*cusp z) huv
    (continuous_const.mul cusp_continuous).continuousOn _ (cusp_continuous.intervalIntegrable _ _)
  intro x hx
  convert (cusp_positive_derivative (hu.trans_lt hx.1)).const_mul (-2) using 1;ring

private theorem cusp_integral {u v : ℝ} (huv : u≤v) :
    (∫ x in u..v,cusp x)=cuspPrimitive v-cuspPrimitive u := by
  by_cases hv : 0<v
  · by_cases hu : 0<u
    · rw [high_integral huv hu.le];simp only [cuspPrimitive,ite_eq_left hu,ite_eq_left hv];ring
    · have h := le_of_not_gt hu
      rw [←intervalIntegral.integral_add_adjacent_intervals
        (cusp_continuous.intervalIntegrable u 0) (cusp_continuous.intervalIntegrable 0 v),
        low_integral h le_rfl,high_integral hv.le le_rfl]
      simp only [cuspPrimitive,ite_eq_left hv,ite_eq_right hu];ring
  · have h := le_of_not_gt hv
    simp only [low_integral huv h,cuspPrimitive,ite_eq_right hv,ite_eq_right (not_lt.mpr (huv.trans h))]

private theorem cusp_primitive_step (z : ℝ) :
    cuspPrimitive z/2+cuspVelocity z=if 0<z then 2*cusp 0 else 0 := by
  by_cases h : 0<z
  · simp only [cuspPrimitive,cuspVelocity,ite_eq_left h];ring
  · simp only [cuspPrimitive,cuspVelocity,ite_eq_right h];ring

/-- The white-noise load of `(a,b]` equals an integral of the true two-sided
position loads and the increment of their twice-velocity loads, pointwise. -/
theorem cusp_interval_inversion {a b : ℝ} (h : a≤b) (x : ℝ) :
    (∫ t in a..b,cusp (x-t))/2 - (cuspVelocity (x-b)-cuspVelocity (x-a)) =
      (if x∈Ioc a b then 2*cusp 0 else 0) := by
  rw [intervalIntegral.integral_comp_sub_left,cusp_integral (sub_le_sub_left h x)]
  rw [show (cuspPrimitive (x-a)-cuspPrimitive (x-b))/2-(cuspVelocity (x-b)-cuspVelocity (x-a)) =
     (cuspPrimitive (x-a)/2+cuspVelocity (x-a))-(cuspPrimitive (x-b)/2+cuspVelocity (x-b)) by ring,
    cusp_primitive_step,cusp_primitive_step]
  by_cases A : a<x
  · by_cases B : b<x
    · simp [Set.mem_Ioc,sub_pos.mpr A,sub_pos.mpr B,not_le.mpr B]
    · simp [Set.mem_Ioc,sub_pos.mpr A,not_lt.mpr (sub_nonpos.mpr (le_of_not_gt B)),A,le_of_not_gt B]
  · have ax : x≤a := le_of_not_gt A
    simp [Set.mem_Ioc,not_lt.mpr (sub_nonpos.mpr ax),not_lt.mpr (sub_nonpos.mpr (ax.trans h)),A]

theorem cusp_interval_scale : 2*cusp 0=sqrt 2 := by
  have p := Real.sqrt_pos.mpr (show (0:ℝ)<2 by norm_num)
  have t := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  simp only [cusp,abs_zero,neg_zero,zero_div,exp_zero]
  field_simp [p.ne'];nlinarith only [t]

/-- Adding both independent exterior pin modes changes no interior noise interval. -/
theorem exterior_intervals_vanish (u v a b : ℝ) :
    (∫ t in a..b,u*exp (-t/2)+v*exp (t/2))/2 -
      (((-u)*exp (-b/2)+v*exp (b/2))-((-u)*exp (-a/2)+v*exp (a/2)))=0 := by
  let X := fun t : ℝ => u*exp (-t/2)+v*exp (t/2)
  let Z := fun t : ℝ => (-u)*exp (-t/2)+v*exp (t/2)
  have deriv (t : ℝ) : HasDerivAt (fun z => 2*Z z) (X t) t := by
    have H := ((((((hasDerivAt_id t).neg.div_const 2).exp).const_mul (-u)).add
      ((((hasDerivAt_id t).div_const 2).exp).const_mul v)).const_mul 2)
    change HasDerivAt (fun z => 2 * ((-u) * exp (-z / 2) + v * exp (z / 2)))
      (2 * ((-u) * (exp (-t / 2) * (-1 / 2)) + v * (exp (t / 2) * (1 / 2)))) t at H
    convert H using 1; dsimp only [X]; ring
  have cont : Continuous X := by unfold X;fun_prop
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (fun t _ => deriv t) (cont.intervalIntegrable a b)
  change (∫ t in a..b,X t)/2-(Z b-Z a)=0
  rw [E];ring

#print axioms exterior_intervals_vanish
#print axioms cusp_interval_inversion
#print axioms cusp_interval_scale
end KiwiLean.R007.Gaussian
