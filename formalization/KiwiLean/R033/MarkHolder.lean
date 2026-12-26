import KiwiLean.R033.PrefixSectionFubini
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
/-! Genuine high-exponent cost of an entire marked level configuration.
The exponent on each ordinary probability can be made arbitrarily
close to one. Plain conditional Cauchy--Schwarz alone is not enough
when the coefficient logarithmic-moment exponent approaches three. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal MeasureTheory

theorem event_holder_price {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {p q:ℝ}(conj:p.HolderConjugate q){f:Ω→ℝ}(fpos:∀x,0≤f x)(fq:MemLp f (ENNReal.ofReal q) μ)
    {E:Set Ω}(me:MeasurableSet E):
    (∫x in E,f x ∂μ)≤(μ.real E)^(1/p)*(∫x,f x^q ∂μ)^(1/q):=by
  classical
  let u:=E.indicator (fun _:Ω=>(1:ℝ))
  have U:MemLp u (ENNReal.ofReal p) μ:=(memLp_const (1:ℝ)).indicator me.nullMeasurableSet
  have up(x:Ω):0≤u x:=by by_cases h:x∈E <;>simp [u,h]
  have e(x:Ω):u x*f x=E.indicator f x:=by by_cases h:x∈E <;>simp [u,h]
  have pow(x:Ω):u x^p=u x:=by by_cases h:x∈E <;>simp [u,h,Real.zero_rpow conj.left_pos.ne']
  have K:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) conj (ae_of_all _ up) (ae_of_all _ fpos) U fq
  simp_rw [e,pow] at K
  rw [integral_indicator me,show (∫x,u x ∂μ)=μ.real E from integral_indicator_one me] at K
  exact K

theorem restricted_product_holder {ι Y W:Type} [Fintype ι] [MeasurableSpace Y] [MeasurableSpace W]
    (ν:ι→Measure Y)[∀i,IsProbabilityMeasure (ν i)](μ:Measure W)[IsProbabilityMeasure μ]
    {p q:ℝ}(conj:p.HolderConjugate q)(w:ι→Y→ℝ)(mw:∀i,Measurable (w i))(wn:∀i y,0≤w i y)
    (iq:∀i,Integrable (fun y=>w i y^q) (ν i))
    {A:Set ((ι→Y)×W)}(ma:MeasurableSet A)(Z:ℝ)(zp:0<Z)
    (dom:∀v,μ.real (Prod.mk v ⁻¹' A)≤Z*(∏i,w i (v i)))
    (E:ι→Set Y)(me:∀i,MeasurableSet (E i)):
    (((Measure.pi ν).prod μ).real (A∩Prod.fst ⁻¹' (Set.pi univ E)))/Z ≤
      ∏i,((ν i).real (E i))^(1/p)*(∫y,w i y^q ∂ν i)^(1/q):=by
  classical
  let V:=Measure.pi ν
  let S:=Set.pi (Set.univ:Set ι) E
  let f:=fun v:ι→Y=>∏i,w i (v i)
  have f0(v:ι→Y):0≤f v:=Finset.prod_nonneg (fun i _=>wn i _)
  have mf:Measurable f:=Finset.measurable_fun_prod _ fun i _=>(mw i).comp (measurable_pi_apply i)
  have power:(fun x=>f x^q)=(fun x:ι→Y=>∏i,w i (x i)^q):=funext fun x=>
      (Real.finsetProd_rpow Finset.univ (fun i=>w i (x i)) (fun i _=>wn i _) q).symm
  have Iq:Integrable (fun x=>f x^q) V:=by rw [power];exact Integrable.fintype_prod iq
  have Qp:0<ENNReal.ofReal q:=ENNReal.ofReal_pos.mpr conj.right_pos
  have Qq:MemLp f (ENNReal.ofReal q) V:=by
    apply (integrable_norm_rpow_iff mf.aestronglyMeasurable Qp.ne' ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs,abs_of_nonneg (f0 _),ENNReal.toReal_ofReal conj.right_pos.le] using Iq
  have q1:1≤q:=by
    have e:=conj.inv_add_inv_eq_inv
    have pos:=inv_pos.mpr conj.left_pos
    by_contra! h
    have inv:1<q⁻¹:= (one_lt_inv₀ conj.right_pos).mpr h
    norm_num only [inv_one] at e
    linarith
  have If:Integrable f V:=Qq.integrable (by exact_mod_cast (ENNReal.ofReal_le_ofReal q1))
  have ms:MeasurableSet S:=MeasurableSet.univ_pi me
  have F:=prefix_section_fubini V μ ma ms
  have L:=integral_mono_of_nonneg (μ:=V.restrict S) (f:=fun v=>μ.real (Prod.mk v ⁻¹' A))
      (ae_of_all _ (fun _=>measureReal_nonneg)) (If.integrableOn.const_mul Z) (ae_of_all _ dom)
  rw [integral_const_mul,←F] at L
  have H:=event_holder_price (μ:=V) conj f0 Qq ms
  have mass:V.real S=∏i,(ν i).real (E i):=by simp only [V,S,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  rw [power,integral_fintype_prod_eq_prod (μ:=ν) (fun i (y:Y)=>w i y^q),mass,
      ←Real.finsetProd_rpow Finset.univ (fun i=>(ν i).real (E i)) (fun _ _=>measureReal_nonneg),
      ←Real.finsetProd_rpow Finset.univ (fun i=>∫y,w i y^q ∂ν i) (fun i _=>integral_nonneg (fun y=>Real.rpow_nonneg (wn i y) _)),
      ←Finset.prod_mul_distrib] at H
  exact ((div_le_iff₀ zp).mpr (by simpa only [mul_comm Z] using L)).trans H
#print axioms restricted_product_holder
end KiwiLean.R033
