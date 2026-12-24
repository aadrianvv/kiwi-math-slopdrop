import KiwiLean.R404.Dec24AffinePrintedSource
/-! Direct statement against Ahlberg–Steif–Pete, Appendix A (p. 23):
the affine Euclidean-disk-normalized process on all real times converges
in the càdlàg topology, and its limiting path has no deterministic-time
jumps. These two deep facts are recorded as *hypotheses*, not re-proved.
All finite lattice paths, common marks and checked readings are fixed
before stating the theorem. `of_affine_laws` is the alternative that
derives the second fact from GPS Proposition 9.6 on separate boxes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter MeasureTheory TopologicalSpace Topology GPSMarks GPSPlane
open scoped ENNReal
variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace (AffineTrajectory Z)] [OpensMeasurableSpace (AffineTrajectory Z)]
def Published98.of_affine_trajectory (h:Z≃ₜBound)(a:ℕ→ℝ)
    (limit:ProbabilityMeasure (AffineTrajectory Z))
    (weak:Tendsto (fun n=>originalMarks.map (packedAffineSample h a n)) atTop (𝓝 limit))
    (metric:∀ x y:AffineTrajectory Z,GPSClockDistance.whole x.run.val y.run.val≤ENNReal.ofReal (dist x y))
    (fixed:∀t:ℝ,∀ᵐx ∂(limit:Measure (AffineTrajectory Z)),ContinuousAt x.run.val t) :
    Published98 h a (AffineTrajectory Z) where
  eval x:=x.run.val
  eval_measurable t:=((measurable_pi_apply t).comp measurable_subtype_coe).comp measurable_trajectory_run
  sample:=packedAffineSample h a
  sample_measurable:=packedAffineSample_measurable h a
  literal n p hp:=ae_of_all _ (affineSample_literal h a n p hp)
  limit:=limit
  weak:=weak
  distance:=metric
  fixed:=fixed
#print axioms Published98.of_affine_trajectory
end KiwiLean.R404.Triangular.DiskThreshold
