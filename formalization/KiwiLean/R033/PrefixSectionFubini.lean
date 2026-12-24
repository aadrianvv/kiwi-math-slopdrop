import KiwiLean.R033.PrefixCauchy
import Mathlib.MeasureTheory.Integral.Prod
/-! Genuine selected-event probabilities under rare-event conditioning.
The unrestricted normalizing probability is kept; no independence after
conditioning is asserted. Marks, including complete coefficient vectors,
may be functions of the individual enlarged block coordinates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
theorem prefix_section_fubini {X W:Type} [MeasurableSpace X] [MeasurableSpace W]
    (V:Measure X)(μ:Measure W) [IsProbabilityMeasure V] [IsProbabilityMeasure μ]
    {A:Set (X×W)} (ma:MeasurableSet A) {E:Set X}(me:MeasurableSet E):
    (V.prod μ).real (A∩Prod.fst ⁻¹' E)=∫x in E,μ.real (Prod.mk x ⁻¹' A) ∂V:=by
  classical
  let B:=A∩Prod.fst ⁻¹' E
  have Bm:MeasurableSet B:=ma.inter (measurable_fst me)
  let f:=B.indicator (fun _:X×W=>(1:ℝ))
  have I:Integrable f (V.prod μ):=(integrable_const 1).indicator Bm
  have U:(V.prod μ).real B = ∫z,f z ∂V.prod μ:=by
    change (V.prod μ).real B=∫z,B.indicator (fun _:X×W=>(1:ℝ)) z ∂V.prod μ
    rw [integral_indicator Bm,integral_const];simp
  change (V.prod μ).real B=_
  rw [U,integral_prod f I,←integral_indicator me]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx:x∈E
  · rw [indicator_of_mem hx]
    have eq:(fun w=>f (x,w))=(Prod.mk x ⁻¹' A).indicator (fun _:W=>(1:ℝ)):=by
      funext w
      by_cases hw:(x,w)∈A <;>simp [f,B,hx,hw]
    rw [eq,integral_indicator (measurable_prodMk_left ma),integral_const]
    simp
  · rw [indicator_of_notMem hx]
    have eq:(fun w=>f (x,w))=(fun _:W=>(0:ℝ)):=by funext w;simp [f,B,hx]
    rw [eq,integral_zero]

theorem conditional_prefix_squared {ι Y W:Type} [Fintype ι] [MeasurableSpace Y] [MeasurableSpace W]
    (ν:ι→Measure Y)[∀i,IsProbabilityMeasure (ν i)](μ:Measure W)[IsProbabilityMeasure μ]
    (w:ι→Y→ℝ) (mw:∀i,Measurable (w i)) (int:∀i,Integrable (fun y=>w i y^2) (ν i))
    {A:Set ((ι→Y)×W)}(ma:MeasurableSet A)(pos:0<((Measure.pi ν).prod μ).real A)
    (dom:∀v,μ.real (Prod.mk v ⁻¹' A) ≤ ((Measure.pi ν).prod μ).real A *∏i,w i (v i))
    {E:Set (ι→Y)}(me:MeasurableSet E):
    ((((Measure.pi ν).prod μ).real (A∩Prod.fst ⁻¹' E))/(((Measure.pi ν).prod μ).real A))^2
       ≤(Measure.pi ν).real E*(∏i,∫y,w i y^2 ∂ν i):=by
  let V:=Measure.pi ν
  let Z:=(V.prod μ).real A
  let M:=(V.prod μ).real (A∩Prod.fst ⁻¹' E)
  have f1(i:ι):Integrable (w i) (ν i):=((memLp_two_iff_integrable_sq (mw i).aestronglyMeasurable).2 (int i)).integrable (by norm_num)
  have I:Integrable (fun v:ι→Y=>∏i,w i (v i)) V:=Integrable.fintype_prod f1
  have F:M=∫x in E,μ.real (Prod.mk x ⁻¹' A) ∂V:=prefix_section_fubini V μ ma me
  have mom:=integral_mono_of_nonneg (μ:=V.restrict E) (f:=fun v=>μ.real (Prod.mk v ⁻¹' A))
      (ae_of_all _ (fun _=>measureReal_nonneg)) (I.integrableOn.const_mul Z) (ae_of_all _ dom)
  rw [integral_const_mul,←F] at mom
  apply product_prefix_cauchy ν w mw int me (div_nonneg measureReal_nonneg pos.le)
  exact (div_le_iff₀ pos).mpr (by simpa only [mul_comm Z] using mom)
#print axioms conditional_prefix_squared
end KiwiLean.R033
