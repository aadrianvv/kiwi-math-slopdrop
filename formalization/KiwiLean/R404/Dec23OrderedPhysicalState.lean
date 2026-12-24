import KiwiLean.R404.Dec23OrderLawCompact
import KiwiLean.R404.Dec23GPSMonotoneChains
import KiwiLean.R404.Dec23GPSQuadLawFromCrossings
/-! Monotone common labels order the genuine compact quad-state laws.
Crossing tests on countably many dense quads separate this order. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter MeasureTheory Metric GPSMarks
open scoped ENNReal Topology
local instance orderedStateCountable : SecondCountableTopology State:=(GPSQuad.quad_state_compact_metric (X:=Plane)).2.2
theorem state_law_antisymm {u v:ProbabilityMeasure State}
    (h:OrderedRead.Dom GPSHereditary.Included u v) (rev:OrderedRead.Dom GPSHereditary.Included v u):u=v:=by
  let I:=testFamily
  have :Countable I:=testFamily_countable.to_subtype
  apply OrderedRead.antisymm (fun q:I=>{x:State|q.val∈x.crossed}) (fun q=>(GPSQuad.fixed_crossing_closed q.val).measurableSet)
    (fun q {_ _} inc hx=>inc (show q.val∈_ from hx)) _ h rev
  intro x y eq
  exact GPSHereditary.State.ext_dense testFamily_dense (fun q hq=>eq (⟨q,hq⟩:I))
theorem encode_included {w v:Config}(R:ℝ) (rp:0<R)
    (more:∀i,w i=true→v i=true):GPSHereditary.Included (encode R rp w) (encode R rp v):=by
  intro q hq
  rw [encode_exact] at hq ⊢
  obtain ⟨K,kc,kn,sub,left,right⟩:=hq
  refine ⟨K,kc,kn,?_,left,right⟩
  intro x hx
  obtain ⟨rect,col⟩:=sub hx
  obtain ⟨i,yes,xt⟩:=mem_iUnion₂.mp col
  exact ⟨rect,mem_iUnion₂.mpr ⟨i,more i yes,xt⟩⟩

theorem state_law_included (R:ℝ) (rp:0<R){p q:Bias}(pq:p≤q):
    OrderedRead.Dom GPSHereditary.Included (meshStateLaw (⟨R,rp⟩,p)) (meshStateLaw (⟨R,rp⟩,q)):=by
  let f:=fun m:Marks=>(encode R rp (configuration p m),encode R rp (configuration q m))
  have side (u:Bias):Measurable (fun m:Marks=>encode R rp (configuration u m)):=
    (continuous_encode R rp).measurable.comp (measurePreserving_configuration u).measurable
  have mf:Measurable f:=(side p).prodMk (side q)
  let a:ProbabilityMeasure Marks:=⟨markLaw,inferInstance⟩
  let law:=a.map f
  refine ⟨law,?_,?_,?_⟩
  · apply Subtype.ext
    change (markLaw.map f).map Prod.fst=(siteLaw p).map (encode R rp)
    rw [Measure.map_map measurable_fst mf,←(measurePreserving_configuration p).map_eq,
      Measure.map_map (continuous_encode R rp).measurable (measurePreserving_configuration p).measurable];rfl
  · apply Subtype.ext
    change (markLaw.map f).map Prod.snd=(siteLaw q).map (encode R rp)
    rw [Measure.map_map measurable_snd mf,←(measurePreserving_configuration q).map_eq,
      Measure.map_map (continuous_encode R rp).measurable (measurePreserving_configuration q).measurable];rfl
  · change ∀ᵐ z ∂markLaw.map f,GPSHereditary.Included z.1 z.2
    exact (ae_map_iff mf.aemeasurable GPSHereditary.included_closed.measurableSet).mpr
      (Eventually.of_forall (fun m=>encode_included R rp (monotone_configuration m pq)))
#print axioms state_law_antisymm
#print axioms state_law_included
end KiwiLean.R404.Triangular.GPSPlane