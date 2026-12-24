import KiwiLean.R404.ShortcutWeakVaryingClock
noncomputable section
namespace KiwiLean.R404.DiskRounding
open Set Filter MeasureTheory
open scoped ENNReal Topology
theorem double_action {P X:Type*}[TopologicalSpace P][TopologicalSpace X](f:P→X→X)
    (hf:Continuous (fun z:P×X=>f z.1 z.2)):Continuous (fun z:P×(X×X)=>(f z.1 z.2.1,f z.1 z.2.2)):=by
  have left:Continuous (fun z:P×(X×X)=>(z.1,z.2.1)):=continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have right:Continuous (fun z:P×(X×X)=>(z.1,z.2.2)):=continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  exact (hf.comp left).prodMk (hf.comp right)
theorem weak_unit_action {P X:Type*}[TopologicalSpace P][PseudoMetricSpace X][MeasurableSpace X][OpensMeasurableSpace X]
    (f:P→X→X)(hf:Continuous (fun z:P×X=>f z.1 z.2)){c:P}(unit:∀x,f c x=x){cs:ℕ→P}
    (sc:Tendsto cs atTop (𝓝 c))(a b:ℕ→ProbabilityMeasure X)(v:ProbabilityMeasure X)
    (base:Tendsto a atTop (𝓝 v))(links:∀n,MeasurePreserving (f (cs n)) (a n:Measure X) (b n:Measure X)):
    Tendsto b atTop (𝓝 v):=by
  have last:MeasurePreserving (f c) (v:Measure X) (v:Measure X):=by
    rw [show f c=id from funext unit];exact MeasurePreserving.id _
  apply tendsto_probabilityMeasure_of_varying_map base _ _ links last ∅ measure_empty
  intro k x y ik xi _
  exact (hf.tendsto (c,y)).comp ((sc.comp ik).prodMk_nhds xi)
#print axioms weak_unit_action
end KiwiLean.R404.DiskRounding