import KiwiLean.R404.RingRoughRelocateBox

/-! Path translation is an exact deterministic identity. It transfers
the test to translated rectangles on the unshifted field. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
theorem located_path (z : ℕ → Site) (d p q : Tile) (b : Bool) :
    located z (openPath d p q b) = openPath (offset z d) (offset z p) (offset z q) b := by
  ext n u
  constructor
  · rintro ⟨x,hx,y,hy,walk⟩
    refine ⟨z n+x,by rwa [mem_offset,add_sub_cancel_left],
      z n+y,by rwa [mem_offset,add_sub_cancel_left],walk.add_left (z n) ?_⟩
    rintro a ⟨ha,col⟩
    exact ⟨by rwa [mem_offset,add_sub_cancel_left],col⟩
  rintro ⟨x,hx,y,hy,walk⟩
  rw [mem_offset,sub_eq_neg_add] at hx hy
  refine ⟨_,hx,_,hy,walk.add_left (-(z n)) ?_⟩
  rintro a ⟨ha,col⟩
  rw [mem_offset,sub_eq_neg_add] at ha
  exact ⟨ha,by simpa only [shiftConfig,Set.mem_ofPred_eq,add_neg_cancel_left] using col⟩

theorem located_vote (z : ℕ → Site) (d p q : Tile) (b : Bool) :
    located z ((testBox d b).vote p q) =
      (testBox (offset z d) b).vote (offset z p) (offset z q) := by
  rw [path_vote,path_vote,← located_path]
  unfold signed
  split <;> rfl

theorem Literal.locate {z : ℕ → Site} (h : Moving z) {E : Signal} (lit : Literal E) :
    Literal (located z E) := by
  obtain ⟨d,p,q,b,rd,w,rp,lp,mp,rq,lq,mq,sub,gap,rfl⟩ := lit
  refine ⟨_,_,_,b,rd.offset h,w.offset z,rp.offset h,lp.offset z,mp.offset z,
    rq.offset h,lq.offset z,mq.offset z,?_,gap.offset z,located_vote ..⟩
  intro n
  constructor
  · intro x hx
    rw [mem_offset] at hx ⊢
    exact (sub n).1 hx
  intro x hx
  rw [mem_offset] at hx ⊢
  exact (sub n).2 hx

#print axioms Literal.locate
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
