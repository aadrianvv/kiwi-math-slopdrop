import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.UniformOn
/-! Honest exposure of arbitrary iid coefficients for a discrete-endpoint
anti-concentration proof. Draw two independent candidate values per
coefficient, then choose one by independent fair bits (or by *any*
independent mask law). The returned coefficient vector has exactly the
original iid product law, even with atoms or an asymmetric distribution.
A fixed positive-probability two-interval separation of the candidates
therefore supplies switchable even monomials. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def chooseCopy (e:Finset ι) (v:ι→ℝ×ℝ) (i:ι):ℝ:=if i∈e then (v i).2 else (v i).1
theorem chooseCopy_fixed (ν:Measure ℝ) [IsProbabilityMeasure ν] (e:Finset ι):
    MeasurePreserving (chooseCopy e) (Measure.pi (fun _:ι=>ν.prod ν)) (Measure.pi (fun _:ι=>ν)):=by
  have E:chooseCopy e=fun v i=>(if i∈e then (Prod.snd:ℝ×ℝ→ℝ) else Prod.fst) (v i):=by
    funext v i;by_cases hi:i∈e <;> simp [chooseCopy,hi]
  rw [E]
  apply measurePreserving_pi (fun _:ι=>ν.prod ν) (fun _:ι=>ν) (f:=fun i=>if i∈e then Prod.snd else Prod.fst)
  intro i
  split_ifs
  · exact measurePreserving_snd
  · exact measurePreserving_fst
theorem chooseCopy_meas : Measurable (fun z:Finset ι × (ι→ℝ×ℝ)=>chooseCopy z.1 z.2):=by
  apply Measurable.of_eval;intro i
  have E:MeasurableSet {z:Finset ι × (ι→ℝ×ℝ)|i∈z.1}:=
    (Set.toFinite {e:Finset ι|i∈e}).measurableSet.preimage measurable_fst
  exact Measurable.ite E (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))
    (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
theorem arbitrary_iid_switch_representation (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (maskLaw:Measure (Finset ι)) [IsProbabilityMeasure maskLaw]:
    MeasurePreserving (fun z:Finset ι × (ι→ℝ×ℝ)=>chooseCopy z.1 z.2)
      (maskLaw.prod (Measure.pi (fun _:ι=>ν.prod ν))) (Measure.pi (fun _:ι=>ν)):=by
  refine ⟨chooseCopy_meas,?_⟩
  ext s hs
  rw [Measure.map_apply chooseCopy_meas hs,Measure.prod_apply (chooseCopy_meas hs)]
  have hfixed (e:Finset ι):(Measure.pi (fun _:ι=>ν.prod ν))
      (Prod.mk e ⁻¹' ((fun z:Finset ι × (ι→ℝ×ℝ)=>chooseCopy z.1 z.2) ⁻¹' s)) =
      (Measure.pi (fun _:ι=>ν)) s :=(chooseCopy_fixed ν e).measure_preimage hs.nullMeasurableSet
  simp_rw [hfixed]
  simp
#print axioms chooseCopy_fixed
#print axioms arbitrary_iid_switch_representation
end KiwiLean.R033
