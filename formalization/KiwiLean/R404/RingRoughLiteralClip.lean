import KiwiLean.R404.RingRoughLiteralBox

/-! Each literal box either misses a given terminal eventually or
cuts it in a rectangle with converging scaled endpoints. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {d p q : Tile} {f g : Level}
theorem joint_sites (d p : Tile) (n : ℕ) :
    (joint d p n).sites = (d n).sites ∩ (p n).sites := by
  ext
  simp only [Rect.sites,joint,mem_ofPred_eq,mem_inter_iff,le_min_iff,max_le_iff]
  tauto

theorem Known.subMax (a : Known (fun n => f n-1)) (b : Known (fun n => g n-1)) :
    Known (fun n => max (f n) (g n)-1) := by
  obtain ⟨x,h⟩ := a
  obtain ⟨y,k⟩ := b
  refine ⟨max x y,?_⟩
  have sm := h.max k
  unfold Slope
  convert sm using 1
  funext n
  simp only [← max_sub_sub_right,Int.cast_max,max_div_div_right (mesh_pos n).le]

theorem Known.min (a : Known f) (b : Known g) :
    Known (fun n => min (f n) (g n)) := by
  obtain ⟨x,h⟩ := a
  obtain ⟨y,k⟩ := b
  refine ⟨Min.min x y,?_⟩
  have sm := h.min k
  unfold Slope
  convert sm using 1
  funext n
  simp only [Int.cast_min,min_div_div_right (mesh_pos n).le]

theorem Rated.joint (a : Rated p) (b : Rated d) : Rated (Banks.joint p d) := by
  simp only [Rated,margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at *
  obtain ⟨l,r,s,t⟩ := a
  obtain ⟨x,y,z,u⟩ := b
  exact ⟨l.subMax x,r.min y,s.subMax z,t.min u⟩

theorem Wide.live (a : Wide d) : Live d := by
  obtain ⟨⟨x,xp,h⟩,⟨y,yp,k⟩⟩ := a
  filter_upwards [h,k] with n ok good
  refine ⟨((d n).xlo,(d n).ylo),le_rfl,?_,le_rfl,?_⟩
  · exact_mod_cast sub_nonneg.mp ((mul_pos xp (mesh_pos n)).le.trans ok)
  exact_mod_cast sub_nonneg.mp ((mul_pos yp (mesh_pos n)).le.trans good)

namespace Room
variable (R : Room) (a b : Bool → Bool)

theorem clip_stable (wide : Wide (R.literal a b)) (old : R.Port p) :
    Locked (fun n => (joint p (R.literal a b) n).sites.Nonempty) := by
  have ⟨src,x,y⟩ := old
  have rate := src.rated
  have left := src.clearX
  have right := src.clearY
  simp only [Offset,Rated,xends,yends,margins,Finset.forall_mem_insert,Finset.mem_singleton,
    forall_eq] at rate left right x y
  have px : Pivot R.w.l R.w.r R.p R.q R.vertical := R.pivot.1
  have py : Pivot R.w.b R.w.t R.p R.q R.horizontal := R.pivot.2
  have hx := px.overlap a rate.1 rate.2.1 left.1.2 left.2.1 x.1 x.2.1
  have hy := py.overlap b rate.2.2.1 rate.2.2.2 right.1.2 right.2.1
    y.2.2.1 y.2.2.2
  obtain ⟨P,eq⟩ := (hx.1.both hx.2).both (hy.1.both hy.2)
  refine ⟨P,?_⟩
  filter_upwards [src.live,wide.live,eq] with n act hit truth
  rw [← truth,joint_sites]
  obtain ⟨u,hu⟩ := act
  obtain ⟨z,hz⟩ := hit
  simp only [Rect.sites,Set.mem_ofPred_eq,literal] at hu hz ⊢
  constructor
  · rintro ⟨t,ht,kt⟩
    simp only [Set.mem_ofPred_eq] at ht kt
    omega
  intro valid
  refine ⟨(max (p n).xlo (lowerCut R.w.l R.vertical a n+1),
    max (p n).ylo (lowerCut R.w.b R.horizontal b n+1)),?_⟩
  simp only [Set.mem_inter_iff,Set.mem_ofPred_eq]
  omega

#print axioms clip_stable
end Room
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
