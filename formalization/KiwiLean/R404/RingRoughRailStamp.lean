import KiwiLean.R404.RingRoughRailLeaf

/-! Exact cuts have no offset. Removing any finite family of boxes
with exact cuts from another such family preserves exactness. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def ExactCut (L : Lines) (f : Level) := ∃ x, f =ᶠ[atTop] L.cut x
def Stamped (L : Lines) (A : Banks) := ∀ d ∈ A, ∀ f ∈ margins d, ExactCut L f

variable {L : Lines} {f g : Level} {d h : Tile} {A B : Banks}

theorem ExactCut.tracks (a : ExactCut L f) : Tracks L f := by
  obtain ⟨x,eq⟩ := a
  exact ⟨x,0,by simp only [add_zero];exact eq⟩

theorem ExactCut.same (a : ExactCut L f) : f =ᶠ[atTop] L.cut (grade f) := by
  obtain ⟨x,eq⟩ := a
  have sm : Slope f x := (L.tracks x).congr' (eq.mono fun _ e => by simp only [e])
  rw [sm.grade_eq]
  exact eq

theorem ExactCut.congr (a : ExactCut L f) (eq : f =ᶠ[atTop] g) : ExactCut L g :=
  ⟨_,eq.symm.trans a.same⟩

theorem ExactCut.min (a : ExactCut L f) (b : ExactCut L g) :
    ExactCut L (fun n => min (f n) (g n)) := by
  rcases a.tracks.order b.tracks with le|le
  · exact a.congr (le.mono fun _ h => (min_eq_left h).symm)
  exact b.congr (le.mono fun _ h => (min_eq_right h).symm)

theorem ExactCut.upper (a : ExactCut L (fun n => f n-1)) (b : ExactCut L g) :
    ExactCut L (fun n => max (f n) (g n+1)-1) := by
  rcases a.tracks.order b.tracks with le|le
  · apply b.congr
    filter_upwards [le] with n h; omega
  apply a.congr
  filter_upwards [le] with n h; omega

theorem stamped_trim (a : ∀ f ∈ margins d, ExactCut L f) (b : ∀ f ∈ margins h, ExactCut L f) :
    Stamped L (Banks.trim d h) := by
  simp only [Stamped,Banks.trim,margins,Finset.forall_mem_insert,Finset.mem_singleton,
    forall_eq] at *
  obtain ⟨xl,xh,yl,yh⟩ := a
  obtain ⟨l,r,s,t⟩ := b
  exact ⟨⟨xl,xh.min l,yl,yh⟩,⟨xl.upper r,xh,yl,yh⟩,
    ⟨xl,xh,yl,yh.min s⟩,⟨xl,xh,yl.upper t,yh⟩⟩

theorem Stamped.avoid (a : Stamped L A) {U : List Tile}
    (b : ∀ d ∈ U, ∀ f ∈ margins d, ExactCut L f) : Stamped L (Banks.avoid A U) := by
  induction U generalizing A with
  | nil => exact a
  | cons h hs ih =>
    rw [List.forall_mem_cons] at b
    apply ih _ b.2
    intro t ht
    obtain ⟨d,hd,m⟩ := Finset.mem_biUnion.mp ht
    exact stamped_trim (a d hd) b.1 t m

theorem Stamped.remove (a : Stamped L A) (b : Stamped L B) :
    Stamped L (Banks.remove A B) :=
  a.avoid (by simpa only [Stamped,Finset.mem_toList] using b)

theorem Stamped.canonical (a : Stamped L A) : Canonical A := by
  intro f hf g hg e
  obtain ⟨d,hd,x⟩ := Finset.mem_biUnion.mp hf
  obtain ⟨k,hk,y⟩ := Finset.mem_biUnion.mp hg
  exact (a d hd f x).same.trans (by rw [e];exact (a k hk g y).same.symm)

#print axioms Stamped.remove
#print axioms Stamped.canonical
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
