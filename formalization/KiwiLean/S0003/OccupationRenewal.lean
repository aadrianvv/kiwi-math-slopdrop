import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
/-! An actual pathwise renewal identity for bounded measurable occupation
potentials, including open-set indicators. The last inspection at s depends
only on the path through s: the usual endpoint Markov property is enough. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter MeasureTheory Real
open scoped Interval Topology

theorem integral_exponential_primitive {f:ℝ→ℝ} {a b:ℝ} (hi:IntervalIntegrable f volume a b) :
    (∫s in a..b, f s*exp (∫u in a..s,f u))=exp (∫u in a..b,f u)-1 := by
  let F:=fun s:ℝ=>∫u in a..s,f u
  have ac:AbsolutelyContinuousOnInterval F a b:=hi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hc:IsCompact (F '' uIcc a b):=isCompact_uIcc.image_of_continuousOn ac.continuousOn
  have lex:LocallyLipschitz exp := (Real.contDiff_exp (n:=1)).locallyLipschitz
  obtain ⟨K,lip⟩:=LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc lex.locallyLipschitzOn
  have et : AbsolutelyContinuousOnInterval (exp ∘ F) a b :=
    lip.comp_absolutelyContinuousOnInterval (fun _ hx=>mem_image_of_mem _ hx) ac
  calc
    _ = ∫s in a..b,deriv (exp ∘ F) s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hi.ae_hasDerivAt_integral] with s hd hs
      have der : HasDerivAt F (f s) s:=hd (uIoc_subset_uIcc hs) a (by simp)
      have ex:=der.exp.deriv
      simpa only [Function.comp_def,mul_comm] using ex.symm
    _ = _ := by
      rw [et.integral_deriv_eq_sub]
      simp only [Function.comp_apply,F,intervalIntegral.integral_same,Real.exp_zero]

theorem pathwise_last_inspection (a T:ℝ) (q:ℝ→ℝ)
    (qi:∀s:ℝ,IntervalIntegrable q volume 0 s) :
    let A:=fun s:ℝ=>∫u in (0:ℝ)..s,q u
    exp (-a*A T)=exp (-a*T)+
      ∫s in (0:ℝ)..T,a*(1-q s)*exp (-a*(T-s))*exp (-a*A s) := by
  intro A
  let f:=fun s:ℝ=>a*(1-q s)
  have fi (s:ℝ):IntervalIntegrable f volume 0 s := (intervalIntegrable_const.sub (qi s)).const_mul a
  have fa (s:ℝ):(∫u in (0:ℝ)..s,f u)=a*(s-A s):=by
    simp only [f,A,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub intervalIntegrable_const (qi s),
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  have ode:=integral_exponential_primitive (fi T)
  calc
    _ = exp (-a*T)*exp (a*(T-A T)) := by rw [←Real.exp_add];congr 1;ring
    _ = exp (-a*T)+exp (-a*T)*(∫s in (0:ℝ)..T,f s*exp (∫u in (0:ℝ)..s,f u)):=by
      rw [ode,fa];ring
    _ = _ := by
      rw [←intervalIntegral.integral_const_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro s _
      change exp (-a*T)*(f s*exp (∫u in (0:ℝ)..s,f u))=a*(1-q s)*exp (-a*(T-s))*exp (-a*A s)
      rw [fa]
      have ex:exp (-a*T)*exp (a*(s-A s))=exp (-a*(T-s))*exp (-a*A s):=by
        rw [←Real.exp_add,←Real.exp_add];congr 1;ring
      change exp (-a*T)*(a*(1-q s)*exp (a*(s-A s)))=_
      calc
        _ = a*(1-q s)*(exp (-a*T)*exp (a*(s-A s))) := by ring
        _ = _ := by rw [ex];ring

#print axioms integral_exponential_primitive
#print axioms pathwise_last_inspection
end KiwiLean.S0003

