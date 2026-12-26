import KiwiLean.R404.RingRoughRationalSnapshot

/-! The same critical coupling reads the box tests at any moving
center whose scaled location converges. No stationarity of the
coupling is required. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def Moving (z : ℕ → Site) := Known (fun n => (z n).1) ∧ Known (fun n => (z n).2)

def located (z : ℕ → Site) (E : Signal) : Signal :=
  fun n => shiftConfig (z n) ⁻¹' E n

variable {z : ℕ → Site} {p q : Tile} {f g : Level}

theorem Known.plus (a : Known f) (b : Known g) : Known (fun n => f n+g n) := by
  obtain ⟨_,x⟩ := a
  obtain ⟨_,y⟩ := b
  exact ⟨_,x.plus y⟩

theorem Known.plus_low (a : Known (fun n => f n-1)) (b : Known g) :
    Known (fun n => f n+g n-1) := by
  simpa only [add_sub_right_comm] using a.plus b

theorem Rated.offset (a : Rated p) (h : Moving z) : Rated (Banks.offset z p) := by
  simp only [Rated,margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at *
  obtain ⟨l,r,s,t⟩ := a
  exact ⟨l.plus_low h.1,r.plus h.1,s.plus_low h.2,t.plus h.2⟩

theorem Spaced.offset (a : Spaced f g) (k : Level) :
    Spaced (fun n => f n + k n) (fun n => g n + k n) := by
  simp only [Spaced,Int.cast_add,add_sub_add_right_eq_sub];exact a

theorem Wide.offset (a : Wide p) (z : ℕ → Site) : Wide (Banks.offset z p) :=
  ⟨a.1.offset (fun n => (z n).1),a.2.offset (fun n => (z n).2)⟩

theorem Long.offset (a : Long p) (z : ℕ → Site) : Long (Banks.offset z p) :=
  a.imp (fun h => h.offset (fun n => (z n).1)) (fun h => h.offset (fun n => (z n).2))

theorem Live.offset (h : Live p) (z : ℕ → Site) : Live (Banks.offset z p) := by
  filter_upwards [h] with n ok
  obtain ⟨x,hx⟩ := ok
  exact ⟨z n+x,by rwa [mem_offset,add_sub_cancel_left]⟩

theorem Remote.offset (h : Remote p q) (z : ℕ → Site) : Remote (Banks.offset z p) (Banks.offset z q) := by
  obtain ⟨d,dp,sep⟩ := h
  refine ⟨d,dp,?_⟩
  filter_upwards [sep] with n high x hx y hy
  rw [mem_offset,sub_eq_neg_add] at hx hy
  simpa only [latticeDist_add_left] using high _ hx _ hy

#print axioms Rated.offset
#print axioms Remote.offset
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
