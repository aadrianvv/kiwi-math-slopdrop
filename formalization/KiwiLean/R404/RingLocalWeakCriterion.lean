import KiwiLean.R404.RingCroppedRoom
/-! Raw weak convergence of actual bounded cropped mesh records. Each finite
room can have its own limiting probability; no cross-room coupling is required. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSRoom
open Filter MeasureTheory TopologicalSpace GPSMarks
open scoped Topology
def LocalWeak (q:ℕ→GPSMarks.Bias):Prop:=∀m:ℕ,0<m→
    PseudoMetrizableSpace (Room m) ∧ ∃ν:ProbabilityMeasure (Room m),
    Tendsto (croppedLaw q m) atTop (𝓝 ν)
#print axioms LocalWeak
end KiwiLean.R404.Triangular.GPSRoom
