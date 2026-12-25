import KiwiLean.R033.MiddleBlock
import KiwiLean.R033.OrdinaryPhysicalKac
/-! True right-end middle word has at most three coefficients.  Its ordinary
mean and hence its expectation under independent remote sign survival cost
exactly its cardinality times E|a| divided by the physical square root. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem physical_middle_mean {Y:Type}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (ν:Measure ℝ)[IsProbabilityMeasure ν](a:Y→ℕ→ℝ)(raw:MeasurePreserving a W (Measure.infinitePi (fun _:ℕ=>ν)))
    (H:MemLp (fun x:ℝ=>x) 2 ν)(n:ℕ)(R:ℝ):
    Measurable (fun z=>middleMark n R (a z)) ∧ Integrable (fun z=>middleMark n R (a z)) W ∧
    (∫z,middleMark n R (a z) ∂W)=((middleSlots n).card:ℝ)*(∫x,|x| ∂ν)/sqrt R:=by
  have ec(i:ℕ):MeasurePreserving (fun z:Y=>a z i) W ν:=(measurePreserving_eval_infinitePi (fun _:ℕ=>ν) i).comp raw
  have J:Integrable (fun x:ℝ=>|x|) ν:=(H.integrable (by norm_num)).abs
  have I(i:ℕ):Integrable (fun z=>|a z i|) W:=(ec i).hasLaw.integrable_comp J
  have e(i:ℕ):(∫z,|a z i| ∂W)=∫x,|x| ∂ν:=(ec i).hasLaw.integral_comp continuous_abs.measurable.aestronglyMeasurable
  have m:Measurable (fun z=> ∑i∈middleSlots n,|a z i|):=Finset.measurable_fun_sum _ (fun i _=>(continuous_abs.measurable.comp (ec i).measurable))
  have ik:Integrable (fun z=>∑i∈middleSlots n,|a z i|) W:=integrable_finsetSum (middleSlots n) (fun i _=>I i)
  refine ⟨m.div_const _,ik.div_const _,?_⟩
  change (∫z,(∑i∈middleSlots n,|a z i|)/sqrt R ∂W)=_
  rw [integral_div,integral_finsetSum (middleSlots n) (fun i _=>I i)]
  simp only [e,Finset.sum_const,nsmul_eq_mul]
#print axioms physical_middle_mean
end KiwiLean.R033
