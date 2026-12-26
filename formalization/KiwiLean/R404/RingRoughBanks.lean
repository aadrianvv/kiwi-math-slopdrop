import KiwiLean.R404.RingRoughMeshSnapshot

/-! A moving terminal admits a finite list of rectangle labels fixed across
all meshes. Clipping can leave empty labels. The endpoints use only
integer offsets, min and max, without case splits depending on the mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

abbrev Tile := ℕ → Rect
abbrev Banks := Finset Tile

namespace Banks
def sites (A : Banks) (n : ℕ) := {x | ∃ d ∈ A, x ∈ (d n).sites}

def single (D : Tile) : Banks := {D}

theorem sites_single (D : Tile) (n : ℕ) : sites (single D) n = (D n).sites := by
  ext; simp [sites,single]

def box (c : ℕ → Site) (r : ℕ → ℕ) : Banks := single fun n => Rect.box (c n) (r n)

theorem sites_box (c : ℕ → Site) (r : ℕ → ℕ) (n : ℕ) :
    sites (box c r) n = boxAround (c n) (r n) := by
  rw [box,sites_single,Rect.box_sites]

def joint (d h : Tile) : Tile := fun n =>
  ⟨max (d n).xlo (h n).xlo,min (d n).xhi (h n).xhi,
   max (d n).ylo (h n).ylo,min (d n).yhi (h n).yhi⟩

def clip (A B : Banks) : Banks := A.biUnion fun d => B.image (joint d)

theorem sites_clip (A B : Banks) (n : ℕ) : sites (clip A B) n = sites A n ∩ sites B n := by
  have eq (d h : Tile) : (joint d h n).sites = (d n).sites ∩ (h n).sites := by
    ext; simp only [Rect.sites,joint,mem_ofPred_eq,mem_inter_iff,le_min_iff,max_le_iff]; tauto
  ext x
  simp only [clip,sites,mem_ofPred_eq,Finset.mem_biUnion,Finset.mem_image,mem_inter_iff]
  constructor
  · rintro ⟨_,⟨d,hd,h,hh,rfl⟩,hx⟩
    rw [eq] at hx
    exact ⟨⟨d,hd,hx.1⟩,h,hh,hx.2⟩
  rintro ⟨⟨d,hd,xd⟩,h,hh,xh⟩
  exact ⟨_,⟨d,hd,h,hh,rfl⟩,by rw [eq]; exact ⟨xd,xh⟩⟩

def trim (d h : Tile) : Banks :=
  {fun n => {d n with xhi := min (d n).xhi ((h n).xlo - 1)},
   fun n => {d n with xlo := max (d n).xlo ((h n).xhi + 1)},
   fun n => {d n with yhi := min (d n).yhi ((h n).ylo - 1)},
   fun n => {d n with ylo := max (d n).ylo ((h n).yhi + 1)}}

theorem sites_trim (d h : Tile) (n : ℕ) :
    sites (trim d h) n = (d n).sites \ (h n).sites := by
  ext
  simp only [sites,trim,mem_ofPred_eq,Finset.exists_mem_insert,Finset.mem_singleton,
    exists_eq_left,Rect.sites,Set.mem_sdiff,le_min_iff,max_le_iff]
  omega

def avoid (A : Banks) : List Tile → Banks
  | [] => A
  | h :: hs => avoid (A.biUnion fun d => trim d h) hs

theorem sites_avoid (A : Banks) (B : List Tile) (n : ℕ) (x : Site) :
    x ∈ sites (avoid A B) n ↔ x ∈ sites A n ∧ ∀ h ∈ B, x ∉ (h n).sites := by
  induction B generalizing A with
  | nil => simp [avoid]
  | cons h hs ih =>
    rw [avoid,ih,List.forall_mem_cons,← and_assoc]
    refine and_congr_left' ?_
    have eq (d) : (∃ e ∈ trim d h, x ∈ (e n).sites) ↔ x ∈ (d n).sites ∧ x ∉ (h n).sites :=
      Set.ext_iff.mp (sites_trim d h n) x
    simp only [sites,mem_ofPred_eq,Finset.mem_biUnion]
    constructor
    · rintro ⟨e,⟨d,hd,he⟩,hx⟩
      obtain ⟨xd,xh⟩ := (eq d).mp ⟨e,he,hx⟩
      exact ⟨⟨d,hd,xd⟩,xh⟩
    rintro ⟨⟨d,hd,xd⟩,xh⟩
    obtain ⟨e,he,hx⟩ := (eq d).mpr ⟨xd,xh⟩
    exact ⟨e,⟨d,hd,he⟩,hx⟩

def remove (A B : Banks) : Banks := avoid A B.toList

theorem sites_remove (A B : Banks) (n : ℕ) :
    sites (remove A B) n = sites A n \ sites B n := by
  ext
  rw [remove,sites_avoid]
  simp only [Finset.mem_toList,Set.mem_sdiff,sites,mem_ofPred_eq,
    not_exists,not_and]

#print axioms sites_clip
#print axioms sites_remove
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
