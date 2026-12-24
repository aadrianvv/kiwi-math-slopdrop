import KiwiLean.R404.Dec23GPSSignedWindowCore
import KiwiLean.R404.Dec23GPSPhysicalGuardMetric

noncomputable section
open Real Set Filter Metric MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks GPSQuad GPSCutoff

def windowAlarm (R r T rate : ℝ) (hr : 0≤rate) (Q : Quad Plane) (keep : Config → Set Site) : Set Marks :=
  {m | ∃ s ∈ Icc (-T) T,
    let a := process rate hr m s
    let b := signedCut rate hr keep m s
    (crossed (region R a) Q ∧ ¬almostCrossed (region R b) r Q) ∨
    (crossed (region R b) Q ∧ ¬almostCrossed (region R a) r Q)}

end KiwiLean.R404.Triangular.GPSPlane
