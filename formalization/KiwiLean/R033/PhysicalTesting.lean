import KiwiLean.R033.ObservedPairData
import KiwiLean.R033.PhysicalStreamDefs
/-! A genuinely varying finite pair of physical Kac survival tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

structure PhysicalTestFamily where
  horizon : ℕ→ℕ
  wide : ∀j,2≤horizon j
  grow : Tendsto horizon atTop atTop
  times : ℕ→Set ℝ
  ne : ∀j,(times j).Nonempty
  range : ∀j,∀t∈times j,2≤exp t ∧ exp t≤(horizon j:ℝ)+2
  left : ℕ→ℝ→ℝ
  right : ℕ→ℝ→ℝ
  cl : ∀j,Continuous (left j)
  cr : ∀j,Continuous (right j)
  nl : ∀j,∀t∈times j,0≤left j t
  nr : ∀j,∀t∈times j,0≤right j t

def PhysicalTestFamily.survival (a:PhysicalTestFamily)(F:FBM (1/2))(j:ℕ):Set (DyadicWorld F):=
  observedPairEvent F (a.horizon j) (fun i z=>(z i).1) (a.times j) (a.left j) (a.right j)

#print axioms PhysicalTestFamily.survival
end KiwiLean.R033
