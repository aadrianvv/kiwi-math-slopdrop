import KiwiLean.R404.Dec24GPSBoxContinuity
import KiwiLean.R404.Dec24PublishedCompatibleClock
/-! Source-facing construction of the published-path package.  It needs
only GPS (9.4) in bounded boxes and the displayed compactification (9.7);
no separate no-fixed-jump statement about the whole plane is presumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter TopologicalSpace MeasureTheory GPSMarks GPSPlane KiwiLean.R398.Arm
open scoped ENNReal Topology
def PublishedBoundaryPath.of_gps_boxes {Z T:Type*} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    (h:Z≃ₜBound) (S:SourceSnapshots) (a:ℕ→ℝ)
    (eval:T→ℝ→Z) (hEval:∀t,Measurable (fun x=>eval x t))
    (sample:ℕ→Marks→T) (hSample:∀ n,Measurable (sample n))
    (lit:∀ (n:ℕ) (p:Bias), 0<a (n+1)→∀ᵐ m ∂markLaw,
      h (eval (sample n m) (linearTime a p (n+1)))=S.encode n (configuration p m))
    (limit:ProbabilityMeasure T) (weak:Tendsto (fun n=>originalMarks.map (sample n)) atTop (𝓝 limit))
    {Y:ℕ→Type*} [∀n,PseudoMetricSpace (Y n)] (obs:∀n,Z→Y n)
    (w:ℕ→ℝ) (w0:∀n,0≤w n) (ws:Summable w)
    (diam:∀ n z z',dist (obs n z) (obs n z')≤1)
    (plane:∀ z z',dist z z' ≤ ∑' n,w n*dist (obs n z) (obs n z'))
    (osc:∀n,PublishedOscillation96 limit (fun x s=>obs n (eval x s)))
    (align:∀ t y,ContinuousAt (eval y) (t-1) → ContinuousAt (eval y) (t+1) →
      ∀x:ℕ→T,Tendsto x atTop (𝓝 y) → ∃ clocks:ℕ→CofinalJ1.GPSClockWindow t≃CofinalJ1.GPSClockWindow t,
      ∀ ε>0,∀ᶠ n in atTop,∀s,dist (clocks n s) s<ε ∧ dist (eval (x n) (clocks n s).val) (eval y s.val)<ε):
    PublishedBoundaryPath h S a T :=
  {eval:=eval,eval_measurable:=hEval,sample:=sample,sample_measurable:=hSample,
   literal:=lit,limit:=limit,weak:=weak,no_fixed_jump:=no_fixed_jump_from_boxes_96 obs w w0 ws diam plane osc,
   align:=align}
#print axioms PublishedBoundaryPath.of_gps_boxes
end KiwiLean.R404.Triangular.DiskThreshold
