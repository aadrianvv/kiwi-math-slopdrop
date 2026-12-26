import KiwiLean.R404.RingRoughLatchFrame

/-! A genuine three-quarter crossing is Cauchy when the child
rectangles at sufficiently fine row resolutions are Cauchy. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Room.Latch
variable {R : Room} (L : R.Latch)
def radius (m n : ℕ) := 3 * railWidth m n
def buffer (m n : ℕ) := railRadius m n + railWidth m n + 2

def rowBits (v : Quadrant) (m n : ℕ) (u : Config) :=
  elbowBits (drawn R.w n) (R.c n) v (fun _ => R.walls n) (fun _ => baseLine L.y n)
    (railRadius m n) (cellsAt (meshRadius n) (1/(m:ℝ))) (radius m n)
    (L.labels m) (R.p n).sites (R.q n).sites R.b u

theorem read (charts : DomainCharts) {G : ℕ → ℝ → Config}
    (law : ∀ n, MeasurePreserving (G n) uniform (siteLaw critical))
    {v : Quadrant} {t : Quadrant → Bool} (pat : elbowPattern t v)
    (tests : ∀ᶠ m in atTop, ∀ j, eventCauchy uniform (fun n =>
      {x | L.rowBits v m n (G n x) j = true})) : Reads G (R.cross t) := by
  obtain ⟨d,dp,order⟩ := PivotalAngle.disk_order charts
  obtain ⟨K,kp,pay⟩ := Shore.balanced_four dp order
  obtain ⟨B,bp,good⟩ := L.frames v
  let Y := (catalog R.stack).card+2
  have edges (n) : (R.walls n).card+(R.walls n).card+3 ≤ 2*Y := by
    have le : (R.walls n).card ≤ (catalog R.stack).card :=
      Finset.card_image_le.trans (by simp)
    dsimp only [Y]
    omega
  have pass := elbow_cauchy_from_rectangles (zero_le_one.trans kp) pay G law
    meshRadius mesh_pos mesh_big (drawn R.w) R.c v (fun n => (R.p n).sites)
    (fun n => (R.q n).sites) R.b L.count Y bp (fun _ n _ => baseLine L.y n)
    (fun _ n _ => R.walls n) (Eventually.of_forall fun _ => Eventually.of_forall edges)
    good tests
  apply eventCauchy_congr _ pass
  refine Eventually.of_forall fun n => ?_
  have eq : piece R.w R.c t n = R.part v n := elbow_pattern_exact pat (drawn R.w n) (R.c n)
  ext
  simp only [cross,crossPiece,eq,Set.mem_preimage,Set.mem_ofPred_eq,part]

#print axioms read
end Banks.Room.Latch
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
