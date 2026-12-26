import KiwiLean.R404.RingRoughLatchClear

/-! Membership in each rectangle and deletion at every tip stabilize
on the full mesh tail. This includes the extra moving tip created
where the displaced rails meet. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Room.Latch
variable {R : Room} (L : R.Latch) {v : Quadrant} {m : ℕ}

theorem point_locked (clr : Clear R v m) (i : L.Label m) {d : Tile} (hd : d ∈ R.stack) :
    Locked (fun n => L.point v m n i ∈ (d n).sites) :=
  locked_membership R.stack_rated (z:=fun n => L.point v m n i)
    (L.point_rate v i false) (L.point_rate v i true)
    (fun _ h => ⟨(clr.point_off i false h).1,(clr.point_off i true h).1⟩) hd

theorem side_locked (clr : Clear R v m) (i : L.Label m) (b : Bool) :
    Locked (fun n => L.point v m n i ∈ elbowRoom (R.c n) v b) := by
  have x := R.vert_rate b
  have y := L.point_rate v i b
  have off := (clr.point_off i b (Finset.mem_image_of_mem grade (R.vert_mem b))).1
  have f := x.less y off.symm
  have g := y.le x off
  rcases v with ⟨s,t⟩
  cases b <;> cases s <;> cases t <;> first | exact f | exact g

theorem test_locked (v : Quadrant) (i : L.Label m) {f : Level} {x : ℝ}
    (rate : Slope f x) (t : ℝ) (ht : t ∈ grades R.stack) (d : ℚ) (eq : x = t+d) :
    Locked (fun n =>
      f n < axisCoord (!i.1) (L.point v m n i) - buffer m n ∨
      axisCoord (!i.1) (L.point v m n i) + buffer m n < f n) := by
  obtain ⟨a,b⟩ := L.buffer_off i ht d
  rw [← eq] at a b
  have y := L.transverse v i
  exact (rate.less (y.minus (buffer_rate m)) a).either ((y.plus (buffer_rate m)).less rate b)

theorem buffer_locked (v : Quadrant) (i : L.Label m) :
    Locked (fun n => offLevels (elbowExtra (fun _ => R.walls n) (R.c n) v
      (radius m n) (!i.1)) (axisCoord (!i.1) (L.point v m n i)) (buffer m n)) := by
  have all := Locked.every (fun f : catalog R.stack => L.test_locked v i
    (R.stack_rated.known f) _ (Finset.mem_image_of_mem grade f.property) 0 (by simp))
  let b := !i.1
  let d : ℚ := if signAxis v b then 3/(m:ℚ) else -(3/(m:ℚ))
  have eq : normal R v m b = grade (R.vert b)+d := by
    unfold normal latchSlope d
    split <;> simp [sub_eq_add_neg]
  have extra := L.test_locked v i (shifted_rate R v m b) _
    (Finset.mem_image_of_mem grade (R.vert_mem b)) d eq
  simpa only [offLevels,elbowExtra,Finset.forall_mem_insert,walls,marks,Finset.forall_mem_image,
    Finset.mem_univ,true_implies,adjusted,b] using extra.both all

theorem stable (clr : Clear R v m) :
    ∃ B : L.Label m → Prop, ∀ᶠ n in atTop, ∀ i, L.enabled v m n i ↔ B i := by
  have every (i : L.Label m) : Locked (fun n => L.enabled v m n i) := by
    have old := L.point_locked clr i (d:=drawn R.w) (by simp [stack,kit])
    have either := (L.side_locked clr i false).either (L.side_locked clr i true)
    exact (old.both either).both (L.buffer_locked v i)
  choose B ok using every
  exact ⟨B,eventually_all.mpr ok⟩

#print axioms stable
end Banks.Room.Latch
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
