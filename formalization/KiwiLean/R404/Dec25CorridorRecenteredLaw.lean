import KiwiLean.R404.Dec25CorridorRecenteredCoupling
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! No stationarity assumption on the continuum full state. The original
and recentered critical fields have the same finite-dimensional experiment
at each mesh, and their full-state laws converge to the respective a.s.
limits. This supplies *the actual common limit law* needed when a fixed
annulus source is quoted with a prescribed critical continuum measure. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory GPSPlane GPSBoundary
open KiwiLean.R398.Arm (critical)
variable [MetrizableSpace Bound]
local instance recenterMetric : MetricSpace Bound := TopologicalSpace.metrizableSpaceMetric Bound

omit [MetrizableSpace Bound] in
private theorem same_law_of_limits {Ω X:Type*}[MeasurableSpace Ω]{μ:Measure Ω}[IsProbabilityMeasure μ]
    [MetricSpace X][MeasurableSpace X][BorelSpace X]
    (G H:ℕ→Ω→X)(g h:Ω→X)(mg:∀n,Measurable (G n))(mh:∀n,Measurable (H n))
    (eg:Measurable g)(eh:Measurable h)(L:∀n,μ.map (G n)=μ.map (H n))
    (cg:∀ᵐ w ∂μ,Tendsto (fun n=>G n w) atTop (𝓝 (g w)))
    (ch:∀ᵐ w ∂μ,Tendsto (fun n=>H n w) atTop (𝓝 (h w))):μ.map g=μ.map h:=by
  have gconv:=tendstoInDistribution_of_ae_tendsto (fun n=>(mg n).aemeasurable) eg.aemeasurable cg
  have hconv:=tendstoInDistribution_of_ae_tendsto (fun n=>(mh n).aemeasurable) eh.aemeasurable ch
  apply tendstoInDistribution_unique G gconv
  refine ⟨fun n=>(mg n).aemeasurable,eh.aemeasurable,hconv.tendsto.congr ?_⟩
  intro n
  exact Subtype.ext (L n).symm

theorem recentered_full_state_law {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}[IsProbabilityMeasure μ]
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (F:ℕ→Ω→Config)(law:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (S:Ω→Bound)(ms:Measurable S)
    (conv:∀ᵐ w ∂μ,Tendsto (fun n=>boundaryFullEncode (R n) (rp n) (F n w)) atTop (𝓝 (S w))):
    ∀z:ℝ×ℝ,μ.map (fun w=>translateBound (-(equilateralCoordinates z)) (S w))=μ.map S:=by
  intro z
  let G:=fun n w=>shiftConfig (latticeFloorSite (R n) z) (F n w)
  let u:= -(equilateralCoordinates z)
  let enc:=fun n=>boundaryFullEncode (R n) (rp n)
  have me (n):Measurable (enc n):=(continuous_boundaryFullEncode _ _).measurable
  obtain ⟨gl,gconv⟩:=recentered_full_state R rp inf F law S conv z
  apply same_law_of_limits (fun n=>enc n ∘ G n) (fun n=>enc n ∘ F n) (translateBound u ∘ S) S
    (fun n=>(me n).comp (gl n).measurable) (fun n=>(me n).comp (law n).measurable)
    ((continuous_translateBound_fixed u).measurable.comp ms) ms _ gconv conv
  intro n
  rw [←Measure.map_map (me n) (gl n).measurable,←Measure.map_map (me n) (law n).measurable,
    (gl n).map_eq,(law n).map_eq]

#print axioms recentered_full_state_law
end KiwiLean.R404.Triangular.DiskThreshold
end

