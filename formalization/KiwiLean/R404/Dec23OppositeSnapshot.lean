import KiwiLean.R404.Dec23BicolourWeakLaw
import KiwiLean.R404.Dec23BiasMeshProbability
import KiwiLean.R404.Dec23ReflectedCircuits
/-! For the ranked Stauffer scaling, a single ordinary fixed signed
marginal weak state determines the opposite physical marginal. Includes
the deterministic simultaneous coupling of the two opposite colours,
without assuming the coupled critical/signed marked trajectory. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter MeasureTheory
open scoped ENNReal Topology
theorem physical_bias_reversal (t:ℝ):
    ∀ᶠ R:ℝ in atTop,unitInterval.symm (nearCriticalProbability t R)=nearCriticalProbability (-t) R:=by
  filter_upwards [nearCriticalProbability_eventually_eq t,nearCriticalProbability_eventually_eq (-t)] with R a b
  apply Subtype.ext
  change 1-(nearCriticalProbability t R:ℝ)=(nearCriticalProbability (-t) R:ℝ)
  rw [a,b];ring

theorem flip_mesh_law (R:ℝ)(rp:0<R)(p:GPSMarks.Bias):
    ProbabilityMeasure.map (⟨siteLaw p,inferInstance⟩:ProbabilityMeasure Config) (fun w=>encode R rp (KiwiLean.R398.flipColors w))=
      meshStateLaw (⟨R,rp⟩,unitInterval.symm p):=by
  apply Subtype.ext
  change (siteLaw p).map (fun w=>encode R rp (KiwiLean.R398.flipColors w))=(siteLaw (unitInterval.symm p)).map (encode R rp)
  rw [←(Pivotal.measurePreserving_flipColors p).map_eq,Measure.map_map (continuous_encode R rp).measurable KiwiLean.R398.measurable_flipColors]
  rfl

theorem opposite_snapshot {ι:Type*}{l:Filter ι}[l.IsCountablyGenerated]
    (R:ι→ℝ)(rp:∀i,0<R i)(big:Tendsto R l atTop)(t:ℝ)(m:ProbabilityMeasure State)
    (one:Tendsto (fun i=>meshStateLaw (⟨R i,rp i⟩,nearCriticalProbability t (R i))) l (𝓝 m)):
    Tendsto (fun i=>meshStateLaw (⟨R i,rp i⟩,nearCriticalProbability (-t) (R i))) l (𝓝 (m.map colourMate)):=by
  let laws:=fun i:ι=>(⟨siteLaw (nearCriticalProbability t (R i)),inferInstance⟩:ProbabilityMeasure Config)
  have both:=physical_opposite_limit R rp big laws m one
  apply both.congr'
  filter_upwards [big.eventually (physical_bias_reversal t)] with i hi
  unfold laws
  rw [flip_mesh_law,hi]

#print axioms flip_mesh_law
#print axioms opposite_snapshot
end KiwiLean.R404.Triangular.GPSPlane