import KiwiLean.P4a.KernelRows
import Mathlib.MeasureTheory.Integral.Pi
/-! An arbitrary event of a dyadic prefix may depend on all its marks,
including auxiliary coefficient randomness. An L² product envelope costs
only one fixed factor per block, hence a polynomial in the prefix length.
This is the transfer needed by the exponential compact-contact lemma. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal

theorem event_cauchy_price {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {f:Ω→ℝ} (hf:MemLp f 2 μ) {E:Set Ω} (hE:MeasurableSet E):
    (∫w in E,f w ∂μ)^2 ≤ μ.real E*(∫w,f w^2 ∂μ):=by
  classical
  let u:=E.indicator (fun _:Ω=>(1:ℝ))
  have hu:MemLp u 2 μ:=(memLp_const (1:ℝ)).indicator hE.nullMeasurableSet
  have H:=KiwiLean.P4a.row_cauchy hu (hf.toLp f)
  rw [←KiwiLean.P4a.sq_integral_toLp hf] at H
  have I:(∫w,u w*(hf.toLp f) w ∂μ)=∫w in E,f w ∂μ:=by
    rw [←integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with w eq
    rw [eq]
    by_cases hw:w∈E <;>simp [u,hw]
  have h:(fun w=>u w^2)=u:=by funext w;by_cases hw:w∈E <;>simp [u,hw]
  rw [I,h,show (∫w,u w ∂μ)=μ.real E from integral_indicator_one hE] at H
  exact H

theorem product_prefix_cauchy {ι Y:Type} [Fintype ι] [MeasurableSpace Y]
    (ν:ι→Measure Y) [∀i,IsProbabilityMeasure (ν i)] (w:ι→Y→ℝ)
    (mw:∀i,Measurable (w i)) (int:∀i,Integrable (fun y=>w i y^2) (ν i))
    {E:Set (ι→Y)} (hE:MeasurableSet E) {v:ℝ} (v0:0≤v)
    (bound:v≤∫x in E,∏i,w i (x i) ∂Measure.pi ν):
    v^2 ≤ (Measure.pi ν).real E * (∏i,∫y,w i y^2 ∂ν i):=by
  classical
  let f:=fun x:ι→Y=>∏i,w i (x i)
  have mf:Measurable f:=Finset.measurable_fun_prod _ fun i _=>(mw i).comp (measurable_pi_apply i)
  have he:(fun x=>f x^2)=(fun x:ι→Y=>∏i,w i (x i)^2):=by
    funext x;exact (Finset.prod_pow ..).symm
  have m2:MemLp f 2 (Measure.pi ν):=by
    apply (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).2
    rw [he];exact Integrable.fintype_prod int
  have C:=event_cauchy_price m2 hE
  rw [he,integral_fintype_prod_eq_prod (μ:=ν) (fun i (y:Y)=>w i y^2)] at C
  exact (pow_le_pow_left₀ v0 bound 2).trans C

theorem dyadic_prefix_polynomial {k n m:ℕ} (h:2^k≤2*n) {C:ℝ} (hC:0≤C)
    (a:C≤(2:ℝ)^m):
    C^k≤(2:ℝ)^m*(n:ℝ)^m:=by
  calc C^k ≤ ((2:ℝ)^m)^k:=pow_le_pow_left₀ hC a k
       _ = ((2:ℝ)^k)^m:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
       _ ≤ ((2:ℝ)*(n:ℝ))^m:=by apply pow_le_pow_left₀ (by positivity);exact_mod_cast h
       _ = _ :=mul_pow .. 
#print axioms product_prefix_cauchy
#print axioms dyadic_prefix_polynomial
end KiwiLean.R033
