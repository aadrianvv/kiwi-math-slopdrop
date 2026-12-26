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
theorem finite_section_fubini {X W:Type} [MeasurableSpace X] [MeasurableSpace W]
    (V:Measure X)(μ:Measure W) [IsFiniteMeasure V] [IsFiniteMeasure μ]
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

#print axioms finite_section_fubini
end KiwiLean.R033
