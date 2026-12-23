import KiwiLean.R404.ShortcutWeakVaryingClock
/-! Weakly continuous pushforward of a fixed probability distribution
under a jointly continuous, continuously parametrized observation. -/
noncomputable section
namespace KiwiLean.R404.DiskRounding
open Set Filter MeasureTheory
open scoped ENNReal Topology
theorem parameter_law {P X:Type*} [TopologicalSpace P] [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X](f:P→X→X)(joint:Continuous (fun z:P×X=>f z.1 z.2))
    (v:ProbabilityMeasure X){b:ℕ→P}{c:P}(lim:Tendsto b atTop (𝓝 c)):
    Tendsto (fun n=>v.map (f (b n))) atTop (𝓝 (v.map (f c))):=by
  have mv (p:P):Measurable (f p):=by
    have H:Continuous (fun x:X=>(p,x)):=continuous_const.prodMk continuous_id
    exact (joint.comp H).measurable
  have pres (p:P):MeasurePreserving (f p) (v:Measure X) (v.map (f p):Measure X):=⟨mv p,rfl⟩
  apply tendsto_probabilityMeasure_of_varying_map (μn:=fun _:ℕ=>v) tendsto_const_nhds
    (fun n=>f (b n)) (f c) (fun n=>pres (b n)) (pres c) ∅ measure_empty
  intro k x y ik xi _
  exact (joint.tendsto (c,y)).comp ((lim.comp ik).prodMk_nhds xi)
#print axioms parameter_law
end KiwiLean.R404.DiskRounding