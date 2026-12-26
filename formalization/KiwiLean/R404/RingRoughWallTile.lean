import KiwiLean.R404.RingRoughWallOrder

/-! One rectangular label stays in the same relative order with every
other aligned label, even if an intersection collapses to a point or
line. The criterion checks all four coordinates. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
structure Aligned (L : Lines) (d : Tile) : Prop where
  xl : Tracks L (fun n => (d n).xlo)
  xh : Tracks L (fun n => (d n).xhi)
  yl : Tracks L (fun n => (d n).ylo)
  yh : Tracks L (fun n => (d n).yhi)

def AlignedSet (L : Lines) (A : Banks) : Prop := ∀ d ∈ A, Aligned L d

variable {L : Lines} {d h : Tile} {A B : Banks}

theorem Tracks.sub {f : Level} (a : Tracks L f) (c : ℤ) :
    Tracks L (fun n => f n-c) := by
  simpa only [sub_eq_add_neg] using a.add (-c)

theorem Aligned.trim (ad : Aligned L d) (ah : Aligned L h) :
    AlignedSet L (Banks.trim d h) := by
  simp only [AlignedSet,Banks.trim,Finset.forall_mem_insert,Finset.mem_singleton,
    forall_eq]
  exact ⟨⟨ad.xl,ad.xh.min (ah.xl.sub 1),ad.yl,ad.yh⟩,
    ⟨ad.xl.max (ah.xh.add 1),ad.xh,ad.yl,ad.yh⟩,
    ⟨ad.xl,ad.xh,ad.yl,ad.yh.min (ah.yl.sub 1)⟩,
    ⟨ad.xl,ad.xh,ad.yl.max (ah.yh.add 1),ad.yh⟩⟩

theorem AlignedSet.join {ι : Type} {F : Finset ι} {G : ι → Banks}
    (all : ∀ i ∈ F, AlignedSet L (G i)) : AlignedSet L (F.biUnion G) := by
  intro t ht
  obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp ht
  exact all i hi t mem

theorem AlignedSet.clip (a : AlignedSet L A) (b : AlignedSet L B) :
    AlignedSet L (Banks.clip A B) := by
  apply AlignedSet.join
  intro d hd t ht
  obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp ht
  exact ⟨(a d hd).xl.max (b h hh).xl,(a d hd).xh.min (b h hh).xh,
    (a d hd).yl.max (b h hh).yl,(a d hd).yh.min (b h hh).yh⟩

theorem AlignedSet.avoid (a : AlignedSet L A) {U : List Tile}
    (b : ∀ t ∈ U, Aligned L t) : AlignedSet L (Banks.avoid A U) := by
  induction U generalizing A with
  | nil => exact a
  | cons h hs ih =>
    rw [List.forall_mem_cons] at b
    exact ih (AlignedSet.join fun d hd => (a d hd).trim b.1) b.2

theorem AlignedSet.remove (a : AlignedSet L A) (b : AlignedSet L B) :
    AlignedSet L (Banks.remove A B) :=
  a.avoid (by simpa only [AlignedSet,Finset.mem_toList] using b)

theorem AlignedSet.move (a : AlignedSet L A) (c : Site) :
    AlignedSet L (Banks.move (fun _ => c) A) := by
  intro d hd
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hd
  exact ⟨(a t ht).xl.add c.1,(a t ht).xh.add c.1,(a t ht).yl.add c.2,(a t ht).yh.add c.2⟩

theorem AlignedSet.edge (a : AlignedSet L A) : AlignedSet L (Banks.edge A) :=
  AlignedSet.join fun d _ => a.remove (a.move (-d))

theorem AlignedSet.near (a : AlignedSet L A) : AlignedSet L (Banks.near A) :=
  AlignedSet.join fun d _ => a.move (-d)

#print axioms AlignedSet.remove
#print axioms AlignedSet.edge
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
