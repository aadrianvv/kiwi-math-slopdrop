import KiwiLean.R404.RingRoughRailRoomSnapshot

/-! All relevant wall levels of a three-quarter room are included
in one fixed catalog. The crossing test is insensitive to moves
that stay within the resulting lattice cells. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Room
variable (R : Room)

def vertical : Level := fun n => (R.c n).1
def horizontal : Level := fun n => (R.c n).2

def centerTile : Tile := fun n =>
  ⟨R.vertical n+1,R.vertical n,R.horizontal n+1,R.horizontal n⟩

def stack : Banks := kit {R.centerTile} R.w R.p R.q
def walls := marks (catalog R.stack)

theorem stack_rated : RatedSet R.stack := by
  apply kit_rated _ R.w R.src.rated R.dst.rated
  simp only [RatedSet,Rated,Finset.mem_singleton,forall_eq,margins,Finset.forall_mem_insert,
    centerTile,add_sub_cancel_right]
  exact ⟨R.pivot.1.rate,R.pivot.1.rate,R.pivot.2.rate,R.pivot.2.rate⟩

theorem vertical_mem : R.vertical ∈ catalog R.stack :=
  Finset.mem_biUnion.mpr ⟨R.centerTile,by simp [stack,kit],by simp [margins,centerTile]⟩

theorem horizontal_mem : R.horizontal ∈ catalog R.stack :=
  Finset.mem_biUnion.mpr ⟨R.centerTile,by simp [stack,kit],by simp [margins,centerTile]⟩

theorem side_fixed (v : Quadrant) (b : Bool) (n : ℕ) :
    FixedBy (R.walls n) (R.walls n) (elbowRoom (R.c n) v b) := by
  intro u z ex ey
  have x := ex (R.c n).1 (Finset.mem_image.mpr ⟨⟨R.vertical,R.vertical_mem⟩,Finset.mem_univ _,rfl⟩)
  have y := ey (R.c n).2 (Finset.mem_image.mpr ⟨⟨R.horizontal,R.horizontal_mem⟩,Finset.mem_univ _,rfl⟩)
  rcases v with ⟨i,j⟩
  cases b <;> cases i <;> cases j <;> simp [elbowRoom,axialHalf] <;> omega

theorem window_fixed (n : ℕ) :
    FixedBy (R.walls n) (R.walls n) (drawn R.w n).sites :=
  fixed_margin (by simp [stack,kit]) n

theorem room_fixed (v : Quadrant) (n : ℕ) :
    FixedBy (R.walls n) (R.walls n)
      ((drawn R.w n).sites ∩ (elbowRoom (R.c n) v false ∪ elbowRoom (R.c n) v true)) ∧
    FixedBy (R.walls n) (R.walls n) (R.p n).sites ∧
    FixedBy (R.walls n) (R.walls n) (R.q n).sites :=
  ⟨(R.window_fixed n).inter ((R.side_fixed v false n).union (R.side_fixed v true n)),
    fixed_margin (by simp [stack,kit]) n,fixed_margin (by simp [stack,kit]) n⟩

structure Latch where
  y : ℝ
  count : ℕ
  low : y+1 ≤ min R.w.l R.w.b - 1
  high : max R.w.r R.w.t + 1 < y+count
  off : ∀ t ∈ grades R.stack, ∀ d : ℚ, y+d ≠ t

theorem latch_exists : Nonempty R.Latch := by
  obtain ⟨y,low,off⟩ := origin (grades R.stack) (min R.w.l R.w.b)
  obtain ⟨count,ok⟩ := exists_nat_gt (max R.w.r R.w.t+1-y)
  exact ⟨⟨y,count,low,by linarith,off⟩⟩

#print axioms stack_rated
#print axioms room_fixed
#print axioms latch_exists
end Banks.Room
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
