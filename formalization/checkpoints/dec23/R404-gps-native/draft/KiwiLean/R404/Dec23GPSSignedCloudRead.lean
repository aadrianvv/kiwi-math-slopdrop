import KiwiLean.R404.Dec23GPSPooledSigns
import KiwiLean.R404.Dec23GPSConditionalFirstClock
import KiwiLean.R404.Dec23GPSSpaceTimeLift

/-! Literal two-sided original process on the retained sites, at every
specified evaluation time, read from a *single* clock cloud whose intensity
is a continuous function of the uncoloured empirical pivotal measure.
This is the measure used by the annealed nonlinear port-network theorem. -/
noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Classical
namespace KiwiLean.R404.GPSPoisson
open Triangular Triangular.GPSMarks
variable {J Z:Type*} [Fintype J] [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z]

def readSigned {I:Type*} (w:I→Bool) (z:I→Z) (τ:J→Bias) (c:Cloud ((Z×Bool)×Bias)):I×J→Bool×Bool :=
  render w (splitFlags (allAt (arrived (taggedSites z)) τ c))

theorem pooled_physical_process (S:Finset Site) {z:S→Z} (inj:Injective z)
    (r T:ℝ) (hr:0≤r) (hT:0<T) (w:Config) (τ:J→Bias) (valid:∀j,0<(τ j:ℝ)):
    clockPairLaw.map (fixedSigned S r T hr w τ)=
      (actualCloud (timed (signedSpatial (spatial (⟨r*T,mul_nonneg hr hT.le⟩:ℝ≥0) z)))).map (readSigned (S.restrict w) z τ) :=by
  let a:ℝ≥0:=⟨r*T,mul_nonneg hr hT.le⟩
  let μ:=actualCloud (timed (spatial a z))
  let ν:=actualCloud (timed (spatial a (taggedSites z)))
  let F:=allAt (arrived z) τ;let G:=allAt (arrived (taggedSites z)) τ
  let P:=Prod.map F F;let Q:=splitFlags ∘ G
  let R:=render (S.restrict w) (J:=J)
  have fr:Measurable F:=Measurable.of_eval (fun ij=>(measurable_pi_apply ij.1).comp (occupancy_meas (siteCell _ _) (siteCell_meas _ _)))
  have gr:Measurable G:=Measurable.of_eval (fun ij=>(measurable_pi_apply ij.1).comp (occupancy_meas (siteCell _ _) (siteCell_meas _ _)))
  have pp:Measurable P:=fr.prodMap fr
  have qq:Measurable Q:=(measurable_of_countable splitFlags).comp gr
  have rr:Measurable R:=measurable_of_countable _
  calc _=(μ.prod μ).map (R ∘ P):=conditional_signed_clock S inj r T hr hT w τ valid
       _=ν.map (R ∘ Q):=by
         rw [←Measure.map_map rr pp,←Measure.map_map rr qq,show ν.map Q=(μ.prod μ).map P from pooled_clock_flags a inj τ]
       _=_:=congrArg (fun m:FiniteMeasure (Z×Bool)=>(actualCloud (timed m)).map (readSigned (S.restrict w) z τ)) (signed_spatial_atoms a z)

omit [Nonempty Z] in
theorem signed_intensity_continuous : Continuous (fun m:FiniteMeasure Z=>timed (signedSpatial m)):=by
  let : MetricSpace Bool:=TopologicalSpace.metrizableSpaceMetric Bool
  let V:ProbabilityMeasure Bias:=⟨volume,inferInstance⟩
  exact (continuous_withTags (X:=Z×Bool) V).comp continuous_signedSpatial

#print axioms pooled_physical_process
#print axioms signed_intensity_continuous
end KiwiLean.R404.GPSPoisson
