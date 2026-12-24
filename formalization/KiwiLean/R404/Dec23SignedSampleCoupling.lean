import KiwiLean.R404.Dec23GPSLimitFromCutoffs
/-! Both measures in the metric cutoff comparison are actual marginals of
the original coupling; the probability of disagreement may be bounded on
the sample space before any weak limit is taken. -/
noncomputable section
namespace KiwiLean.R404.GPSCutoff
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

theorem coupled_map_of_sample {Ω X:Type*} [MeasurableSpace Ω] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ:ProbabilityMeasure Ω) {f g:Ω→X} (mf:Measurable f) (mg:Measurable g)
    {δ:ℝ}(dn:0≤δ) (close:(μ:Measure Ω).real {w|δ<dist (f w) (g w)}≤δ):
    CoupledWithin (μ.map f) (μ.map g) δ:=by
  let pair:=fun w=> (f w,g w)
  have both:Measurable pair:=mf.prodMk mg
  refine ⟨μ.map pair,⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · change ((μ:Measure Ω).map pair).map Prod.fst=(μ:Measure Ω).map f
    rw [Measure.map_map measurable_fst both];rfl
  · change ((μ:Measure Ω).map pair).map Prod.snd=(μ:Measure Ω).map g
    rw [Measure.map_map measurable_snd both];rfl
  · have bm:MeasurableSet {xy:X×X|δ<dist xy.1 xy.2}:=(isOpen_lt continuous_const continuous_dist).measurableSet
    rw [ProbabilityMeasure.map_apply' μ both.aemeasurable bm,ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) dn]
    exact close

#print axioms coupled_map_of_sample
end KiwiLean.R404.GPSCutoff