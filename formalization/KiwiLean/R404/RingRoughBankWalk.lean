import KiwiLean.R404.RingRoughBanks

/-! Taking a one-step contact or detecting the outer edge needs only a
fixed finite collection of translates. All six triangular directions,
including diagonal steps into reentrant corners, are retained. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def offset (c : ℕ → Site) (d : Tile) : Tile := fun n =>
  ⟨(d n).xlo + (c n).1, (d n).xhi + (c n).1,
   (d n).ylo + (c n).2, (d n).yhi + (c n).2⟩

def move (c : ℕ → Site) (A : Banks) : Banks := A.image (offset c)

theorem mem_move (c : ℕ → Site) (A : Banks) (n : ℕ) (x : Site) :
    x ∈ sites (move c A) n ↔ x - c n ∈ sites A n := by
  have eq (d : Tile) : x ∈ (offset c d n).sites ↔ x - c n ∈ (d n).sites := by
    simp only [offset,Rect.sites,mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub]
    omega
  simp only [move,sites,mem_ofPred_eq,Finset.mem_image]
  constructor
  · rintro ⟨_,⟨d,h,rfl⟩,hx⟩
    exact ⟨d,h,(eq d).mp hx⟩
  rintro ⟨d,h,hx⟩
  exact ⟨_,⟨d,h,rfl⟩,(eq d).mpr hx⟩

theorem sites_move (c : ℕ → Site) (A : Banks) (n : ℕ) :
    sites (move c A) n = translated (c n) (sites A n) := by
  ext x
  rw [mem_move,translated,mem_image]
  constructor
  · exact fun h => ⟨x-c n,h,add_sub_cancel ..⟩
  rintro ⟨y,h,rfl⟩
  simpa only [add_sub_cancel_left]

def steps := (finite_boxAround 0 1).toFinset.filter (adjacent 0)

theorem step (x d : Site) : d ∈ steps ↔ adjacent x (x+d) := by
  have eq : adjacent x (x+d) ↔ adjacent 0 d := by
    simpa only [add_zero] using adjacent_add_left_iff x 0 d
  rw [steps,Finset.mem_filter,Set.Finite.mem_toFinset,eq]
  exact ⟨And.right,fun h => ⟨adjacent_latticeDist_le_one h,h⟩⟩

def near (A : Banks) : Banks := steps.biUnion fun d => move (fun _ => -d) A

def edge (A : Banks) : Banks :=
  steps.biUnion fun d => remove A (move (fun _ => -d) A)

theorem mem_join {ι : Type} (F : Finset ι) (G : ι → Banks) (n : ℕ) (x : Site) :
    x ∈ sites (F.biUnion G) n ↔ ∃ i ∈ F, x ∈ sites (G i) n := by
  simp only [sites,mem_ofPred_eq,Finset.mem_biUnion]
  exact ⟨fun ⟨t,⟨i,h,ht⟩,hx⟩ => ⟨i,h,t,ht,hx⟩,fun ⟨i,h,t,ht,hx⟩ => ⟨t,⟨i,h,ht⟩,hx⟩⟩

theorem sites_near (A : Banks) (n : ℕ) : sites (near A) n = shore (sites A n) := by
  ext x
  simp only [near,mem_join,mem_move,sub_neg_eq_add,step x]
  constructor
  · exact fun ⟨d,h,hx⟩ => ⟨x+d,hx,h⟩
  rintro ⟨y,hy,h⟩
  exact ⟨y-x,by simpa only [add_sub_cancel] using h, by simpa only [add_sub_cancel] using hy⟩

theorem sites_edge (A : Banks) (n : ℕ) :
    sites (edge A) n = sites A n ∩ Rim.portEdge (sites A n) := by
  ext x
  simp only [edge,mem_join,sites_remove,Set.mem_sdiff,mem_move,sub_neg_eq_add,step x]
  constructor
  · exact fun ⟨d,h,hx,hy⟩ => ⟨hx,x+d,h,hy⟩
  rintro ⟨hx,y,h,hy⟩
  exact ⟨y-x,by simpa only [add_sub_cancel] using h,hx,by simpa only [add_sub_cancel] using hy⟩

#print axioms sites_near
#print axioms sites_edge
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
