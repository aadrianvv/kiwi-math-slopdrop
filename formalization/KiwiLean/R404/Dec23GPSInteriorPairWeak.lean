import KiwiLean.R404.Dec23GPSQuadLawFromCrossings
import KiwiLean.R404.Dec23GPSInteriorNativeEncoding
import KiwiLean.R404.Dec23InteriorWeakCalibration

/-! Concrete physical GPS-state instance of the weak calibration. There
is no Skorokhod or configuration coupling assumption. The disk radius is
right-good for the actual limiting signed state law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

theorem interior_pair_weakly_calibrated
    {R:ℕ→ℝ}(grow:Tendsto R atTop atTop){p:ℝ→Icc (0:ℝ) 1}
    (chart:GPSArc.InteriorArcCharts PhysicalPlane)
    {q C β:ℝ}(qp:0<q)(q1:q≤1)(C0:0≤C)(bp:0<β)(physical:ShortcutUnitPublishedInputs p q C β)
    (ν:Measure State)[IsFiniteMeasure ν](z w:PhysicalPlane){r:ℝ}(rp:0<r)(sep:2*r<dist z w)
    (good:ShortcutRightGood (fun a=>ν.real (interiorQuadTopology.limitPair z w a)) r):
    WeaklyCalibratedBit (fun n=>siteLaw (p (R n))) ν (fun n=>interiorEncode (R n))
      (fun n=>{ω|shortcutConnection (R n) (closedBall z r) (closedBall w r) ω})
      (interiorQuadTopology.limitPair z w r):=by
  exact weaklyCalibratedBit_fullPlaneDiskPair_interior (D:=interiorQuadTopology) interiorEncode interiorEncode_realizes grow chart qp q1 C0 bp physical ν z w rp sep good

#print axioms interior_pair_weakly_calibrated
end KiwiLean.R404.Triangular.GPSPlane
end
