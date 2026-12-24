import KiwiLean.R404.Dec24AffineCadlagMarks
import KiwiLean.R404.Dec24PrintedCircleProvider

/-! The microscopic process, its measurability, each deterministic
evaluation, and the literal common-label relation are all explicit.
The probabilistic inputs here really are (i) weak convergence of the
ordinary, unmarked integer mesh process and (ii) Prop. 9.6 in bounded
boxes under its limiting law. The path metric is a presentation of the
printed (9.8); no time alignment or fixed-jump premise is required. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter MeasureTheory TopologicalSpace Topology GPSMarks GPSPlane
open scoped ENNReal
/- The subtype of a function carries the pointwise topology by default.
Wrap the same trajectories so their topological instance must instead come
from the selected Skorokhod metric, while retaining the coordinate sigma-field. -/
structure AffineTrajectory (Z:Type*) [TopologicalSpace Z] where
  run : GPSMarks.Path Z
variable {Z:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
instance : MeasurableSpace (AffineTrajectory Z) := MeasurableSpace.comap AffineTrajectory.run inferInstance

omit [BorelSpace Z] in
theorem measurable_trajectory_run : Measurable (AffineTrajectory.run (Z:=Z)) := measurable_iff_comap_le.mpr le_rfl

def packedAffineSample (h:Z≃ₜBound)(a:ℕ→ℝ)(n:ℕ)(m:Marks):AffineTrajectory Z := ⟨affineSample h a n m⟩
theorem packedAffineSample_measurable (h:Z≃ₜBound)(a:ℕ→ℝ)(n:ℕ):Measurable (packedAffineSample h a n) := by
  rintro _ ⟨v,hv,rfl⟩
  exact affineSample_measurable h a n hv

variable [PseudoMetricSpace (AffineTrajectory Z)] [OpensMeasurableSpace (AffineTrajectory Z)]
def Published98.of_affine_laws (h:Z≃ₜBound)(a:ℕ→ℝ)
    (limit:ProbabilityMeasure (AffineTrajectory Z))
    (weak:Tendsto (fun n=>originalMarks.map (packedAffineSample h a n)) atTop (𝓝 limit))
    (metric:∀ x y:AffineTrajectory Z,GPSClockDistance.whole x.run.val y.run.val≤ENNReal.ofReal (dist x y))
    (χ:GPSPlane.Plane≃ₜℝ×ℝ) {Y:ℕ→Type*} [∀i,MetricSpace (Y i)] (present:∀i,SourceBoxState χ i ≃ₜ Y i)
    (osc:∀i,PublishedOscillation96 limit (fun x s=>present i (sourceBoxRestriction χ
      (separatedToRaw.symm (h (x.run.val s))) i))) : Published98 h a (AffineTrajectory Z) :=
  Published98.of_actual_boxes h a (fun x t=>x.run.val t)
    (fun t=>((measurable_pi_apply t).comp measurable_subtype_coe).comp measurable_trajectory_run)
    (packedAffineSample h a) (packedAffineSample_measurable h a)
    (fun n p ap=>ae_of_all _ (affineSample_literal h a n p ap)) limit weak metric χ present osc
#print axioms Published98.of_affine_laws
end KiwiLean.R404.Triangular.DiskThreshold
