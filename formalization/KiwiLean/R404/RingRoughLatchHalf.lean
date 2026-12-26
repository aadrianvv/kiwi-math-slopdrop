import KiwiLean.R404.RingRoughLatchGate

/-! Every child with a macroscopic gap is itself a rectangular
observation with the same window and pivot. The color is unchanged. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Room
def mask (v : Quadrant) (b : Bool) (x : Quadrant) :=
  if b then decide (x.2 = v.2) else decide (x.1 = v.1)

theorem cartesian_mask (v : Quadrant) (b : Bool) : cartesianPattern (mask v b) := by
  cases b
  · exact ⟨fun i => decide (i = v.1),fun _ => true,fun i => by simp [mask]⟩
  exact ⟨fun _ => true,fun i => decide (i = v.2),fun i => by simp [mask]⟩

variable (R : Room)

theorem mask_sites (v : Quadrant) (b : Bool) (n : ℕ) :
    piece R.w R.c (mask v b) n = (elbowRect (drawn R.w n) (R.c n) v b).sites := by
  rw [elbow_rect_sites]
  ext z
  rcases v with ⟨i,j⟩
  cases b <;> cases i <;> cases j <;> simp [piece,mask,whichSide,elbowRoom,axialHalf]

def query (v : Quadrant) (b : Bool) (p q : Tile) :=
  crossPiece R.w R.c (mask v b) p q R.b

theorem query_measurable (v : Quadrant) (b : Bool) (p q : Tile) (n : ℕ) :
    MeasurableSet (R.query v b p q n) := by
  simp only [query,crossPiece,sameColour_sites]
  apply path_measurable
  intro x
  by_cases h : x ∈ piece R.w R.c (mask v b) n
  · simp only [mem_ofPred_eq,mem_inter_iff,h,true_and]
    exact (measurableSet_singleton R.b).preimage (measurable_pi_apply _)
  simp [h]

theorem query_reverse (v : Quadrant) (b : Bool) (p q : Tile) :
    R.query v b p q = R.query v b q p := by
  ext
  exact ⟨fun ⟨x,hx,y,hy,w⟩ => ⟨y,hy,x,hx,w.symm⟩,fun ⟨x,hx,y,hy,w⟩ => ⟨y,hy,x,hx,w.symm⟩⟩

def replace {p q : Tile} (a : R.Port p) (b : R.Port q) (gap : Remote p q) : Room where
  w := R.w
  c := R.c
  p := p
  q := q
  b := R.b
  pivot := ⟨⟨R.pivot.1.rate,R.pivot.1.middle,a.2.1,b.2.1⟩,
    ⟨R.pivot.2.rate,R.pivot.2.middle,a.2.2,b.2.2⟩⟩
  src := a.1
  dst := b.1
  gap := gap

#print axioms mask_sites
#print axioms query_measurable
end Banks.Room
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
