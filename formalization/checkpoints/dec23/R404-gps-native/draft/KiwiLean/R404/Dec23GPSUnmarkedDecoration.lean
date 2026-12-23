import KiwiLean.R404.Dec23GPSUnmarkedGraphJoin

/-! Any finite family of ordinary unmarked critical observables can be
assembled one at a time from the separate joint results with their common
critical state. Includes all the patches needed for ALL finitely many
rounded clock patterns simultaneously. No product-independence hypothesis
on overlapping patches, and no new joint nearcritical prior. -/
noncomputable section
open Real Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
namespace KiwiLean.R404.GPSUnmarked
variable {A B C I:Type*}
  [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [CompleteSpace A]
  [MetricSpace B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] [CompleteSpace B]
  [MetricSpace C] [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C] [CompleteSpace C]

theorem attach_decoration {l:Filter I} [l.IsCountablyGenerated]
    (p:I→ProbabilityMeasure ((A×B)×C)) (m:ProbabilityMeasure (A×B)) (m₀:ProbabilityMeasure A)
    (base:m.map Prod.fst=m₀) (c:A→C) (mc:Measurable c)
    (prior:Tendsto (fun n=>(p n).map Prod.fst) l (𝓝 m))
    (next:Tendsto (fun n=>(p n).map (fun q=>(q.1.1,q.2))) l (𝓝 (m₀.map (fun a=>(a,c a))))):
    Tendsto p l (𝓝 (m.map (fun q=>(q,c q.1)))):=by
  apply unmarked_graph_join p m Prod.fst continuous_fst c mc prior
  have eq:m₀.map (fun a=>(a,c a))=m.map (fun q=>(q.1,c q.1)):=by
    apply Subtype.ext;rw [←base];change ((m:Measure (A×B)).map Prod.fst).map (fun a=>(a,c a))=_
    rw [Measure.map_map (measurable_id.prodMk mc) measurable_fst];rfl
  rw [←eq];exact next
#print axioms attach_decoration
end KiwiLean.R404.GPSUnmarked
