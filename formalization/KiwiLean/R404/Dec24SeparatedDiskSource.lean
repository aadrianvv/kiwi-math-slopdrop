import KiwiLean.R404.Dec24GPSGaugeQuotient
import KiwiLean.R404.Dec24PublishedDiskPair
/-! An actual canonical published source: arbitrary embedded quads,
identified when and only when their original GPS boundary gauge
vanishes, with the original strict crossing-containment order and
hit/miss topology. There is *no* supplied bijection/quotient between the
source and the chart space. Compact metrizability of the standard
quad-crossing space belongs to its quoted topology theorem. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter TopologicalSpace MeasureTheory GPSMarks GPSPlane KiwiLean.R398.Arm
open scoped ENNReal Topology
abbrev SepBound := GPSHereditary.State (GPSHereditary.quotientOrder boundOrder (show IsOpen {p:_×_|boundOrder p.1 p.2} from isOpen_interior))
def separatedToRaw : SepBound ≃ₜ Bound := (GPSHereditary.separatedStateHomeomorph (r:=boundOrder) (show IsOpen {p:_×_|boundOrder p.1 p.2} from isOpen_interior)).symm
instance : MeasurableSpace SepBound := borel _
instance : BorelSpace SepBound := ⟨rfl⟩
variable [MetrizableSpace SepBound]
local instance separatedMetric : MetricSpace SepBound := metrizableSpaceMetric SepBound
variable {T:Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
theorem critical_signed_pair_from_separated_GPS_source
    {D:ℝ→Set Site}{C d:ℝ}(geom:Clock.DiskDomains D C)(positive:0<d)
    (sharp:Clock.Sharp (fun R=>Clock.annularWeight (D R)) d)
    (P:PublishedBoundaryPath separatedToRaw literalSource (fun n=>Clock.weight (Clock.diskExit n)) T) (t:ℝ) :
    ∃ m:ProbabilityMeasure (State×State),∀(R:ℕ→ℝ)(rp:∀i,0<R i), Tendsto R atTop atTop →
      Tendsto (fun i=>pairOfStates (R i) (rp i) critical (nearCriticalProbability t (R i))) atTop (𝓝 m) :=
  critical_signed_pair_from_published_disk_inputs separatedToRaw geom positive sharp P t
#print axioms separatedToRaw
#print axioms critical_signed_pair_from_separated_GPS_source
end KiwiLean.R404.Triangular.DiskThreshold
