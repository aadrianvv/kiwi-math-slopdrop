import Mathlib.Probability.HasLaw
/-! Genuine finite reduction from a dependent-coordinate ambient mark
space to independent full replicas of that space. If the inspected
coordinates are mutually independent under the ambient law, inspecting
one in each independent replica preserves every event of their entire
values, including the marks attached to both Gaussian channels. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory
open scoped ENNReal

theorem finite_block_replica_law {ι κ Y:Type*}[Fintype κ][MeasurableSpace Y]
    {X:ι→Type*}[∀i,MeasurableSpace (X i)](W:Measure Y)[IsProbabilityMeasure W]
    (e:(i:ι)→Y→X i)(me:∀i,Measurable (e i))(ind:iIndepFun e W)
    (j:κ→ι)(inj:Function.Injective j):
    let B:=fun k:κ=>W.map (e (j k))
    MeasurePreserving (fun y:Y=>fun k=>e (j k) y) W (Measure.pi B) ∧
    MeasurePreserving (fun z:κ→Y=>fun k=>e (j k) (z k)) (Measure.pi (fun _:κ=>W)) (Measure.pi B):=by
  let B:=fun k:κ=>W.map (e (j k))
  let _ :∀k,IsProbabilityMeasure (B k):=fun k=>(Measure.isProbabilityMeasure_map_iff (me _).aemeasurable).2 inferInstance
  have E(k:κ):MeasurePreserving (e (j k)) W (B k):=⟨me _,rfl⟩
  have h:iIndepFun (fun k:κ=>e (j k)) W:=ind.precomp inj
  exact ⟨⟨Measurable.of_eval (fun k=>me (j k)),(h.hasLaw_pi (fun k=>(E k).hasLaw)).map_eq⟩,
      measurePreserving_pi (fun _:κ=>W) B E⟩

theorem finite_block_replica_probability {ι κ Y:Type*}[Fintype κ][MeasurableSpace Y]
    {X:ι→Type*}[∀i,MeasurableSpace (X i)](W:Measure Y)[IsProbabilityMeasure W]
    (e:(i:ι)→Y→X i)(me:∀i,Measurable (e i))(ind:iIndepFun e W)
    (j:κ→ι)(inj:Function.Injective j){A:Set ((k:κ)→X (j k))}(mA:MeasurableSet A):
    W.real {y|(fun k=>e (j k) y)∈A}=(Measure.pi (fun _:κ=>W)).real {z|(fun k=>e (j k) (z k))∈A}:=by
  obtain ⟨A0,B0⟩:=finite_block_replica_law W e me ind j inj
  exact congrArg ENNReal.toReal ((A0.measure_preimage mA.nullMeasurableSet).trans (B0.measure_preimage mA.nullMeasurableSet).symm)
#print axioms finite_block_replica_probability
end KiwiLean.R033
