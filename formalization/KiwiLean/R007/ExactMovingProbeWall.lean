import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Portmanteau
/-! A weakly converging physical record and a deterministic moving
vector of entrance offsets may be tested in one inequality. Only the
single zero level at the limiting vector must be null. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
theorem moving_probe_wall {E H:Type*}[MetricSpace E][SecondCountableTopology E][MeasurableSpace E][BorelSpace E]
    [MetricSpace H][SecondCountableTopology H][MeasurableSpace H][BorelSpace H]
    (μ:ℕ→ProbabilityMeasure E)(ν:ProbabilityMeasure E)(weak:Tendsto μ atTop (𝓝 ν))
    (d:ℕ→H)(v:H)(h:Tendsto d atTop (𝓝 v))(F:E×H→ℝ)(fc:Continuous F)
    (null:ν.toMeasure {x|F (x,v)=0}=0):
    Tendsto (fun n=>(μ n).toMeasure.real {x|0≤F (x,d n)}) atTop (𝓝 (ν.toMeasure.real {x|0≤F (x,v)})):=by
  let B:=F ⁻¹' Ici 0
  have bm:MeasurableSet B:=fc.measurable measurableSet_Ici
  have sub: frontier B ⊆ F ⁻¹' {(0:ℝ)}:=by
    simpa only [B,frontier_Ici] using fc.frontier_preimage_subset (Ici (0:ℝ))
  have target (m:ProbabilityMeasure E)(t:H)(S:Set (E×H))(sm:MeasurableSet S):
      (ProbabilityMeasure.prod m (diracProba t)).toMeasure S=m.toMeasure ((fun x=>(x,t)) ⁻¹' S):=by
    change (m.toMeasure.prod (Measure.dirac t)) S = _
    rw [Measure.prod_dirac]
    exact Measure.map_apply (show Measurable (fun x:E=>(x,t)) from measurable_id.prodMk measurable_const) sm
  have bd:(ProbabilityMeasure.prod ν (diracProba v)).toMeasure (frontier B)=0:=by
    rw [target _ _ _ isClosed_frontier.measurableSet]
    have inc : (fun x:E=>(x,v)) ⁻¹' frontier B ⊆ {x|F (x,v)=0}:=by
      intro x hx;exact sub (show (x,v)∈frontier B from hx)
    exact measure_mono_null inc null
  have W:=ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (weak.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp h))
  have C:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' W bd
  change Tendsto (fun n=>(ProbabilityMeasure.prod (μ n) (diracProba (d n))).toMeasure B) atTop
    (𝓝 ((ProbabilityMeasure.prod ν (diracProba v)).toMeasure B)) at C
  simp only[target _ _ B bm] at C
  exact (ENNReal.tendsto_toReal (measure_ne_top ν.toMeasure _)).comp C
#print axioms moving_probe_wall
end KiwiLean.R007.BlockFourier.MacroBridge
