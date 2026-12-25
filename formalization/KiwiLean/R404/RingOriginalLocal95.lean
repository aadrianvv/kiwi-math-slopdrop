import KiwiLean.R404.RingLocalGPSLimit
/-! Honest fixed-time weak convergence and single-quad (9.2) on each bounded disk.
The bounded source may use its own compatible metric; no full-plane metric
or measure, consistency between domains, trajectory, or joint probabilities. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSRoom
open Filter MeasureTheory TopologicalSpace Topology
def Local95 (q:ℕ→GPSMarks.Bias):Prop:=∀m:ℕ,0<m→
    PseudoMetrizableSpace (Room m) ∧ ∃ν:ProbabilityMeasure (Room m),
    Tendsto (croppedLaw q m) atTop (𝓝 ν) ∧ ∀F:DTest m,
      ClosedJoint.Price atTop (croppedLaw q m) ν (bit F)
theorem Local95.slices {q:ℕ→GPSMarks.Bias}(w:Local95 q):LocalSlices q:=by
 intro m mp
 obtain ⟨space,ν,lim,tests⟩:=w m mp
 let : PseudoMetrizableSpace (Room m):=space
 exact ⟨ν,ClosedJoint.upper_of_weak lim,tests⟩
#print axioms Local95.slices
end KiwiLean.R404.Triangular.GPSRoom
