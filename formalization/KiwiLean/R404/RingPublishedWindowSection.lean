import KiwiLean.R404.RingCountablePrintedSnapshot
import KiwiLean.R404.RingOpenFinitePerimeter
/-! An original scalar GPS Corollary 4.16 source on regular open subsets
of the inner face of the fixed annulus. Each singleton-window coupling may
have its own underlying probability space and own limiting real variable. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalTest
open Set Filter MeasureTheory ProbabilityTheory GPSBump KiwiLean.R398.Arm
open scoped ENNReal Topology
def rawWindowLaw (U:Set ℂ) (R:ℝ):Measure ℝ:=(siteLaw critical).map (fun w=>
    (((pivots (faceSites R) (atomScale R) (mesh R) (fun x=>important x R) w:FiniteMeasure ℂ):Measure ℂ)).real U)
def Original416:Prop:=∀U:Set ℂ, IsOpen U→U⊆Metric.ball 0 (1/2:ℝ)→
    Measure.hausdorffMeasure 1 (frontier U)<⊤→CoupledL2 atTop (rawWindowLaw U)
theorem Original416.samples (h:Original416):Scalar416:=by
 intro j
 exact h (axialOpen (probeWidth j)) (axialOpen_open _)
   ((open_inside (probeWidth_small j)).trans (Metric.ball_subset_ball (by norm_num)))
   (finite_open_frontier _)
#print axioms Original416.samples
end KiwiLean.R404.Triangular.PivotalTest
namespace KiwiLean.R404.Triangular.DiskThreshold
open Filter MeasureTheory GPSPlane PivotalTest
open scoped Topology
theorem one_native_anchor_from_printed_416_95 {d:ℝ}(dp:0<d)
    (disk:Clock.Sharp (fun r=>Clock.annularWeight (Clock.roundedDisk r)) d)
    (critical_windows:Original416)(signed_slice:GPSRoom.Local95 fixedSquareBias):
    ∃(v:ProbabilityMeasure GPSPlane.State)(a:ℝ),0<a ∧ Tendsto (natBiasLaw fixedSquareBias) atTop (𝓝 v) ∧
    Tendsto (fun n:ℕ=>((fixedSquareBias n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-a)):=
 one_native_anchor_from_416_and_95 dp disk critical_windows.samples signed_slice
#print axioms one_native_anchor_from_printed_416_95
end KiwiLean.R404.Triangular.DiskThreshold
