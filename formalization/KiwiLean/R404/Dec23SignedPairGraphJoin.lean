import KiwiLean.R404.Dec23GPSUnmarkedGraphJoin
/-! Genuine ordinary two-time state convergence plus the two separate
graph observables suffice. There is NO joint critical-area + signed-pair
measurement hypothesis and no independence of these measurements. -/
noncomputable section
namespace KiwiLean.R404.GPSUnmarked
open Set Filter MeasureTheory
open scoped ENNReal Topology Classical
variable {X Y C T I:Type*}
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [CompleteSpace Y]
  [MetricSpace C] [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C] [CompleteSpace C]
  [MetricSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] [CompleteSpace T]

private theorem mapped_twice {A B D:Type*}[MeasurableSpace A][MeasurableSpace B][MeasurableSpace D]
    (q:ProbabilityMeasure A)(f:A→B)(g:B→D)(mf:Measurable f)(mg:Measurable g):
    (q.map f).map g=q.map (fun x=>g (f x)):=by
  apply Subtype.ext
  exact Measure.map_map mg mf

theorem pair_and_critical_weights {l:Filter I}[l.IsCountablyGenerated]
    (P:I→ProbabilityMeasure (((X×Y)×C)×T))(m:ProbabilityMeasure (X×Y))
    (W:X→C)(B:Y→T)(mw:Measurable W)(mb:Measurable B)
    (states:Tendsto (fun n=>(P n).map (fun q=>q.1.1)) l (𝓝 m))
    (old:Tendsto (fun n=>(P n).map (fun q=>(q.1.1.1,q.1.2))) l (𝓝 (m.map (fun q=>(q.1,W q.1)))))
    (bits:Tendsto (fun n=>(P n).map (fun q=>(q.1.1.2,q.2))) l (𝓝 (m.map (fun q=>(q.2,B q.2))))):
    Tendsto (fun n=>(P n).map (fun q=>(q.2,q.1.2))) l (𝓝 (m.map (fun q=>(B q.2,W q.1)))):=by
  let p:=fun n=>(P n).map Prod.fst
  let η:=m.map (fun q=>(q,W q.1))
  have gW:Measurable (fun q:X×Y=>(q,W q.1)):=measurable_id.prodMk (mw.comp measurable_fst)
  have st:Tendsto (fun n=>(p n).map Prod.fst) l (𝓝 m):=by
    apply states.congr
    intro n;exact (mapped_twice (P n) Prod.fst Prod.fst measurable_fst measurable_fst).symm
  have C0:Tendsto (fun n=>(p n).map (fun q=>(q.1.1,q.2))) l (𝓝 (m.map (fun q=>(q.1,W q.1)))):=by
    apply old.congr
    intro n;exact (mapped_twice (P n) Prod.fst (fun q=>(q.1.1,q.2)) measurable_fst
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).symm
  have withC:Tendsto p l (𝓝 η):=unmarked_graph_join p m Prod.fst continuous_fst W mw st C0
  let signed:=fun q:(X×Y)×C=>q.1.2
  have cs:Continuous signed:=continuous_snd.comp continuous_fst
  have withB:Tendsto (fun n=>(P n).map (fun q=>(signed q.1,q.2))) l (𝓝 (η.map (fun q=>(signed q,B (signed q))))) := by
    have H:η.map (fun q=>(signed q,B (signed q)))=m.map (fun q=>(q.2,B q.2)):=
      mapped_twice m _ _ gW (cs.measurable.prodMk (mb.comp cs.measurable))
    rw [H];exact bits
  have joint:=unmarked_graph_join P η signed cs B mb withC withB
  let proj:=fun q:(((X×Y)×C)×T)=>(q.2,q.1.2)
  have cq:Continuous proj:=continuous_snd.prodMk (continuous_snd.comp continuous_fst)
  have J:=((ProbabilityMeasure.continuous_map cq).tendsto _).comp joint
  have keep:Measurable (fun q:(X×Y)×C=>(q,B (signed q))):=measurable_id.prodMk (mb.comp cs.measurable)
  have seq:(η.map (fun q=>(q,B (signed q)))).map proj=m.map (fun q=>(B q.2,W q.1)):=by
    rw [mapped_twice η _ _ keep cq.measurable]
    exact mapped_twice m _ _ gW (cq.measurable.comp keep)
  rw [←seq]
  exact J

#print axioms pair_and_critical_weights
end KiwiLean.R404.GPSUnmarked
end
