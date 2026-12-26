import KiwiLean.R404.RingRoughRailFresh

/-! A new active gate is long, wholly inside the original domain,
and regular relative to both possible child windows. Both updated
terminals inherit the same hypotheses as the incoming pair. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Plan
variable {A : Banks} {w : Seam.Window} {p q : Tile} (D : Plan A w p q) {m : ℕ}

theorem patch_tip (size : D.Geometry m) (free : D.Fresh m)
    {i : D.Label m} (active : ∀ᶠ n in atTop, D.enable m n i) (s : Bool) :
    Tip A (w.cut true s D.l D.u) (D.patch m i) := by
  have buf := D.buffer size active
  have side := side_levels w (B:=kit A w p q) (by simp [kit])
  obtain ⟨e,ep,g⟩ := size
  refine ⟨D.patch_rate i,?_,?_,?_,?_,?_,?_⟩
  · exact Eventually.of_forall fun n => ⟨D.pt m n i,by
      rw [patch,Rect.box_sites];simp [boxAround,latticeDist_self]⟩
  · left
    refine ⟨e,ep,?_⟩
    filter_upwards [g] with n geo
    simp only [patch,Rect.box,Int.cast_add,Int.cast_sub,Int.cast_natCast]
    linarith only [geo.1,Nat.cast_nonneg (α:=ℝ) (railRadius m n)]
  · filter_upwards [buf,g] with n ok geo
    rw [patch,Rect.box_sites]
    intro x hx
    exact (ok x ((show latticeDist _ _ ≤ railRadius m n from hx).trans
      (by have := geo.2.1;omega))).1.1
  · intro f hf k hk eq
    have old : grade k ∈ grades (kit A w p q) := kit_grades (Finset.mem_image_of_mem grade hk)
    rw [marginal] at hf
    rcases Finset.mem_union.mp hf with x|y
    · exact (free i f x (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (eq.symm ▸ old)))).elim
    exact (D.transverse i y old eq).elim
  · intro f hf
    have off := free i f hf
    simp only [Finset.mem_insert,not_or] at off
    have left : grade f ≠ w.l := fun eq => off.2.2 (eq.symm ▸ side.1)
    have right : grade f ≠ w.r := fun eq => off.2.2 (eq.symm ▸ side.2.1)
    cases s
    · exact ⟨left,off.2.1⟩
    exact ⟨off.1,right⟩
  intro f hf
  have h := And.intro (D.transverse i hf side.2.2.1) (D.transverse i hf side.2.2.2)
  cases s <;> exact h

theorem child_tips (size : D.Geometry m) (free : D.Fresh m)
    (left : Tip A w p) (right : Tip A w q) (j : Slot (D.Label m)) (used : D.passes m j) :
    Tip A (D.child m j) (D.source m j) ∧ Tip A (D.child m j) (D.sink m j) := by
  have src := D.keep left (by simp [kit])
  have dst := D.keep right (by simp [kit])
  rcases j with b|i|i|⟨i,j⟩
  · exact ⟨src b,dst b⟩
  · exact ⟨src i.1,D.patch_tip size free (i:=i) used i.1⟩
  · exact ⟨D.patch_tip size free (i:=i) used (!i.1),dst (!i.1)⟩
  exact ⟨D.patch_tip size free (i:=i) (used.mono fun _ h => h.2.1) j.1,
    D.patch_tip size free (i:=j) (used.mono fun _ h => h.2.2) j.1⟩

#print axioms child_tips
end Banks.Plan
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
