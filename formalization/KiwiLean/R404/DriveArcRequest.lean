import KiwiLean.R404.DriveArcOpen
import KiwiLean.R404.DriveRootRim

/-! A single observable in a panel of nested boundary arcs. Each test
checks whether a connected network reaches its designated segment,
or the entire rim, in the same site configuration. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {k n : ℕ} {a b : ℤ} {P : Rect}

open KiwiLean.R404.GPSRoom.Signals

structure Request (k : ℕ) (b : ℤ) (x : Site) where
  lower : ℤ
  rim : Bool
  count : ℕ
  ports : Fin count → Rect
  span : Wide 2 k lower b
  inside : ∀ i, InteriorPort k (ports i)
  joined : JoinedPorts ports
  mark : ∃ i, x ∈ (ports i).sites

namespace Request
variable {x : Site} (J : Request k b x)

def wire := if J.rim then Observer.full else source k J.lower b
def area := network k J.ports
def check : Signal :=
  if J.rim then fun n => ⋃ i, arm k (J.ports i) n else contacts k J.lower b J.ports

theorem measured (n : ℕ) : MeasurableSet (J.check n) := by
  unfold check
  split
  · exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => path_ms _ _ _ true _
  exact MeasurableSet.iUnion fun _ => path_ms _ _ _ true _

theorem target : Observer.Target k x J.area := by
  obtain ⟨i,m⟩ := J.mark
  exact ⟨Observer.inside J.span.kp (J.inside i) m,isCompact_iUnion (fun _ => window_compact _ _),
    network_connected _ J.joined k,mem_iUnion.mpr ⟨i,window_mem m k⟩,
    iUnion_subset fun i => (J.inside i).sub J.span.kp⟩

theorem regular : Robust J.wire J.area (fun n => k*n) := by
  unfold wire area
  split
  · unfold Robust
    simp only [near,Observer.full_hit,Observer.full_future]
    exact network_regular J.ports J.span.kp J.inside
  exact robust J.ports J.span J.inside

theorem same : ∀ᶠ n in atTop, hit J.wire J.area (k*n) = J.check n := by
  have large := J.target.toInside.scale
  filter_upwards [eventually_gt_atTop (0:ℕ),large.eventually J.span.near] with n pos run
  unfold wire area check
  split
  · rw [Observer.full_hit,Rhombus.network_hit]
    exact iUnion_congr fun i => (J.inside i).hit_eq J.span.kp pos
  rw [network_hit]
  exact iUnion_congr fun i => hit_eq J.span (J.inside i) run.1 pos

#print axioms regular
#print axioms same
end Request

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
