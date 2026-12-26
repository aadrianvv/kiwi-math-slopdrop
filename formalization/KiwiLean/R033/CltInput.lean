import KiwiLean.R033.CltGroup
import Mathlib.Probability.HasLaw
/-! The convolution law in the normal approximation is the law of the
actual sum of iid input coordinates, not only an auxiliary recurrence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem finite_sum_hasLaw {Ω ι:Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P:Measure Ω} [IsProbabilityMeasure P] (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (X:ι→Ω→ℝ) (ind:iIndepFun X P) (ma:∀j,Measurable (X j))
    (law:∀j,HasLaw (X j) ν P) (s:Finset ι):
    HasLaw (∑j∈s,X j) (iidSumLaw ν s.card) P:=by
  induction s using Finset.induction_on with
  | empty=>
    rw [Finset.sum_empty,Finset.card_empty,iidSumLaw]
    apply (hasLaw_dirac_of_ae_eq (X:=fun _:Ω=>(0:ℝ)) (P:=P) (Filter.EventuallyEq.rfl)).congr
    filter_upwards [] with ω; rfl
  | @insert j s hj ih=>
    rw [sum_insert hj,card_insert_of_notMem hj,iidSumLaw]
    exact (ind.indepFun_finsetSum_of_notMem ma hj).symm.hasLaw_add (law j) ih

def groupStatistic (n:ℕ) (v:Fin n→ℝ):ℝ:=(∑j:Fin n,v j)/√(n:ℝ)
theorem groupStatistic_meas (n:ℕ):Measurable (groupStatistic n):=by unfold groupStatistic;fun_prop

theorem coordinate_group_law (ν:Measure ℝ) [IsProbabilityMeasure ν] (n:ℕ):
    MeasurePreserving (groupStatistic n) (Measure.pi (fun _:Fin n=>ν)) (normalizedSum ν n):=by
  let V:=Measure.pi fun _:Fin n=>ν
  let X:=fun (j:Fin n) (v:Fin n→ℝ)=>v j
  have I:iIndepFun X V:=iIndepFun_pi (μ:=fun _:Fin n=>ν) (X:=fun _=>id) (fun _=>measurable_id.aemeasurable)
  have L(j:Fin n):HasLaw (X j) ν V:=(measurePreserving_eval (fun _:Fin n=>ν) j).hasLaw
  have H:=finite_sum_hasLaw ν X I measurable_pi_apply L univ
  simp only [card_univ,Fintype.card_fin] at H
  have D:HasLaw (fun z:ℝ=>z/√(n:ℝ)) (normalizedSum ν n) (iidSumLaw ν n):=hasLaw_map (by fun_prop)
  refine HasLaw.measurePreserving ?_ (groupStatistic_meas n)
  apply (D.fun_comp H).congr
  filter_upwards [] with v
  simp [groupStatistic,Finset.sum_apply,X]
#print axioms coordinate_group_law
end KiwiLean.R033
