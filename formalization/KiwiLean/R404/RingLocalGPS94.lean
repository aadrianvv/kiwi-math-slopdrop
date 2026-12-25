import KiwiLean.R404.RingBoundedTrajectory
import KiwiLean.R404.RingLocalWeakCriterion
/-! Evaluating at the *initial* time of the finite GPS window [-1,1].
This is different from evaluating at -1 inside a larger interval. For the
existence of a single negative snapshot, no identification with the latter
evaluation, Prop. 9.6, or crossing probabilities (9.2) is needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSRoom
open Filter MeasureTheory TopologicalSpace GPSClockDistance DiskThreshold
open scoped ENNReal Topology
def LocalProcess94 (m:ℕ):Prop :=
 ∃ H:MetrizableSpace (Room m),
   let _ : MetrizableSpace (Room m):=H
   let _ : MetricSpace (Room m):=metrizableSpaceMetric (Room m)
   ∃ sk:PseudoMetricSpace (Trajectory m),
     let _ : PseudoMetricSpace (Trajectory m):=sk
     ∃om:OpensMeasurableSpace (Trajectory m),
     let _ : OpensMeasurableSpace (Trajectory m):=om
     (∀x y:Trajectory m,interval 1 (run x) (run y)≤ENNReal.ofReal (dist x y)) ∧
     ∃ν:ProbabilityMeasure (Trajectory m), Tendsto (boundedProcessLaw m) atTop (𝓝 ν)
theorem localWeak_of_94 (src:∀m:ℕ,0<m→LocalProcess94 m):LocalWeak fixedSquareBias:=by
 intro m mp
 obtain ⟨H,sk,om,metric,ν,weak⟩:=src m mp
 let : MetrizableSpace (Room m):=H
 let : MetricSpace (Room m):=metrizableSpaceMetric (Room m)
 let : PseudoMetricSpace (Trajectory m):=sk
 let : OpensMeasurableSpace (Trajectory m):=om
 have lip:LipschitzWith 1 (fun x:Trajectory m=>run x (-1)):=by
   apply LipschitzWith.of_dist_le_mul
   intro x y
   simpa only [NNReal.coe_one,one_mul] using (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp
     ((left_endpoint_le_interval zero_le_one (run x) (run y)).trans (metric x y))
 refine ⟨inferInstance,ν.map (fun x=>run x (-1)),?_⟩
 exact (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ weak lip.continuous).congr (initial_law m)
#print axioms localWeak_of_94
end KiwiLean.R404.Triangular.GPSRoom
