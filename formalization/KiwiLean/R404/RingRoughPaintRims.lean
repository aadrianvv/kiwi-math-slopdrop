import KiwiLean.R404.RingRoughPaintSteps

/-! Translated rim and gate labels remain aligned even at
half-open endpoints and corners. A one-layer shift of the inner
rim only changes the integer offsets. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
open Nolin.Gates
variable {L : Lines} {r : ℕ → ℕ} {c : ℕ → Site} {l : ℕ}

theorem moved_whole (d : AlignedSet L (box c r)) (j : ℕ) :
    AlignedSet L (move c (whole (fun n => r n+j))) := by
  simp only [AlignedSet,box,single,Finset.mem_singleton,forall_eq] at d
  simp only [AlignedSet,move,whole,sides,Finset.forall_mem_image,Finset.forall_mem_insert,
    Finset.mem_singleton,forall_eq]
  have xl := d.xl.sub j
  have xh := d.xh.add j
  have yl := d.yl.sub j
  have yh := d.yh.add j
  refine ⟨⟨xl.congr ?_,xh.congr ?_,yl.congr ?_,yl.congr ?_⟩,
    ⟨xh.congr ?_,xh.congr ?_,(yl.add 1).congr ?_,yh.congr ?_⟩,
    ⟨xl.congr ?_,(xh.sub 1).congr ?_,yh.congr ?_,yh.congr ?_⟩,
    ⟨xl.congr ?_,xl.congr ?_,(yl.add 1).congr ?_,(yh.sub 1).congr ?_⟩⟩
  all_goals
    refine Eventually.of_forall fun n => ?_
    simp only [Rect.box,offset,Nat.cast_add]
    omega

def MovingSteps (L : Lines) (c : ℕ → Site) (r : ℕ → ℕ) :=
  ∀ k : ℤ, Tracks L (fun n => (c n).1+k*r n) ∧ Tracks L (fun n => (c n).2+k*r n)

theorem MovingSteps.row (s : MovingSteps L c r) (i : Fin (8*l)) :
    AlignedSet L (move c (Banks.row r i)) := by
  let v := rimAt l i.val
  have eq (n) : rowPoint l (r n) i = (v.1*r n,v.2*r n) := by
    rw [Corridor.rowPoint,rim_mul]
  simp only [AlignedSet,move,Banks.row,box,single,Finset.forall_mem_image,
    Finset.mem_singleton,forall_eq]
  refine ⟨(s (v.1-2)).1.congr ?_,(s (v.1+2)).1.congr ?_,
    (s (v.2-2)).2.congr ?_,(s (v.2+2)).2.congr ?_⟩
  all_goals
    refine Eventually.of_forall fun n => ?_
    simp only [offset,Rect.box,eq,Nat.cast_mul,Nat.cast_ofNat];ring

theorem MovingSteps.sides (s : MovingSteps L c r) {u t : ℕ → ℕ}
    (inner : Stamped L (box c u)) (outer : Stamped L (box c t)) (idx : GateIndex l) :
    AlignedSet L (move c (start r idx)) ∧ AlignedSet L (move c (finish r u t idx)) := by
  rcases idx with ⟨_,i | j | ⟨i,j⟩⟩
  · exact ⟨s.row i,moved_whole inner.aligned 1⟩
  · exact ⟨s.row j,moved_whole outer.aligned 0⟩
  exact ⟨s.row i,s.row j⟩

#print axioms MovingSteps.sides
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
