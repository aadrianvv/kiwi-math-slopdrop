import KiwiLean.R404.Dec24PrintedMetricSource
import KiwiLean.R404.Dec24PublishedGPS96Boxes
/-! Final source form: whole-plane weak convergence for the printed
trajectory metric (9.8); Prop. 9.6 only in individual actual bounded
domains, with their own metric presentations and no uniform modulus.
The critical and signed observations refer to the SAME lattice labels.
No trajectory alignment, whole-plane continuity, or native-state
convergence is put in as an independent probabilistic assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter TopologicalSpace Topology MeasureTheory GPSMarks GPSPlane
open scoped ENNReal
variable {Z T:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

def Published98.of_actual_boxes (h:Z≃ₜBound) (a:ℕ→ℝ)
    (ev:T→ℝ→Z) (B:∀ t,Measurable (fun x=>ev x t))
    (sample:ℕ→Marks→T) (bs:∀n,Measurable (sample n))
    (lit:∀ (n:ℕ)(p:Bias),0<a (n+1)→∀ᵐ m ∂markLaw,
      h (ev (sample n m) (linearTime a p (n+1)))=literalSource.encode n (configuration p m))
    (limit:ProbabilityMeasure T)(weak:Tendsto (fun n=>originalMarks.map (sample n)) atTop (𝓝 limit))
    (metric:∀ x y,GPSClockDistance.whole (ev x) (ev y)≤ENNReal.ofReal (dist x y))
    (χ:GPSPlane.Plane≃ₜℝ×ℝ) {Y:ℕ→Type*} [∀i,MetricSpace (Y i)] (present:∀i,SourceBoxState χ i ≃ₜ Y i)
    (osc:∀i,PublishedOscillation96 limit (fun x s=>present i (sourceBoxRestriction χ
      (separatedToRaw.symm (h (ev x s))) i))) : Published98 h a T where
  eval:=ev
  eval_measurable:=B
  sample:=sample
  sample_measurable:=bs
  literal:=lit
  limit:=limit
  weak:=weak
  distance:=metric
  fixed:=by
    let H:=h.trans separatedToRaw.symm
    intro t
    filter_upwards [no_fixed_jump_from_actual_boxes (fun x s=>H (ev x s)) χ present osc t] with x hx
    exact (H.comp_continuousAt_iff (ev x) t).mp hx

theorem Published98.physical_from_circle_clock {h:Z≃ₜBound}
    (P:Published98 h (fun n=>Clock.weight (Clock.diskExit n)) T) {D:ℝ→Set Site} {C d:ℝ}
    (circles:∀ᶠ R in atTop,Clock.BoundaryCircle (D R) R C)(positive:0<d)
    (sharp:Clock.Sharp (fun R=>Clock.annularWeight (D R)) d) (t:ℝ):
    ∃ Q:ProbabilityMeasure (Bound×State),∀ H:NearCriticalSpatialPath t,∀(R:ℕ→ℝ)(rp:∀i,0<R i),
      Tendsto R atTop atTop → Tendsto (fun i=>ProbabilityMeasure.map
        (⟨shortcutUniformProduct,inferInstance⟩:ProbabilityMeasure (Site→ℝ))
        (fun z=>(boundaryFullEncode (R i) (rp i) (shortcutThresholdConfig KiwiLean.R398.Arm.critical z),
         GPSPlane.encode (R i) (rp i) (shortcutThresholdConfig (H.p (R i)) z)))) atTop (𝓝 Q) :=
  P.moving_physical_pair positive
    ((Clock.center_from_physical_annuli (Clock.disk_domains_of_boundary_circles circles) positive sharp).comp
      tendsto_natCast_atTop_atTop) t

#print axioms Published98.of_actual_boxes
#print axioms Published98.physical_from_circle_clock
end KiwiLean.R404.Triangular.DiskThreshold
