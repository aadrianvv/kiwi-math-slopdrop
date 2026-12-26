import KiwiLean.R404.RingRoughRailFrame
import KiwiLean.R404.Dec25CorridorSlotProjection

/-! Every deterministic yes/no comparison used by a cut stabilizes on
the entire fine-mesh tail. The test for membership in a prism uses
its actual integer lower and upper thresholds. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def Locked (P : ℕ → Prop) : Prop := ∃ Q : Prop, ∀ᶠ n in atTop, P n ↔ Q

variable {P Q : ℕ → Prop} {f g : Level} {x y : ℝ}

theorem Locked.both (a : Locked P) (b : Locked Q) : Locked (fun n => P n ∧ Q n) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  exact ⟨p ∧ q,(h.and k).mono fun _ m => and_congr m.1 m.2⟩

theorem Locked.either (a : Locked P) (b : Locked Q) : Locked (fun n => P n ∨ Q n) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  exact ⟨p ∨ q,(h.and k).mono fun _ m => or_congr m.1 m.2⟩

theorem Locked.every {ι : Type} [Fintype ι] {R : ℕ → ι → Prop}
    (a : ∀ i, Locked (fun n => R n i)) : Locked (fun n => ∀ i, R n i) := by
  choose r h using a
  exact ⟨∀ i, r i,(eventually_all.mpr h).mono fun _ m => forall_congr' m⟩

theorem Locked.some {ι : Type} [Fintype ι] {R : ℕ → ι → Prop}
    (a : ∀ i, Locked (fun n => R n i)) : Locked (fun n => ∃ i, R n i) := by
  choose r h using a
  exact ⟨∃ i, r i,(eventually_all.mpr h).mono fun _ m => exists_congr m⟩

theorem Slope.less (a : Slope f x) (b : Slope g y) (ne : x ≠ y) :
    Locked (fun n => f n < g n) := by
  refine ⟨x < y,?_⟩
  rcases ne.lt_or_gt with lt|gt
  · filter_upwards [(a.add 1).order b lt] with n ok
    exact iff_of_true (by omega) lt
  filter_upwards [b.order a gt] with n ok
  exact iff_of_false ok.not_gt gt.not_gt

theorem Slope.le (a : Slope f x) (b : Slope g y) (ne : x ≠ y) :
    Locked (fun n => f n ≤ g n) := by
  obtain ⟨p,h⟩ := b.less a ne.symm
  exact ⟨¬p,h.mono fun _ eq => not_lt.symm.trans (not_congr eq)⟩

theorem Slope.plus (a : Slope f x) (b : Slope g y) :
    Slope (fun n => f n+g n) (x+y) := by
  unfold Slope at *
  simpa only [Int.cast_add,add_div] using a.add b

theorem Slope.minus (a : Slope f x) (b : Slope g y) :
    Slope (fun n => f n-g n) (x-y) := by
  unfold Slope at *
  simpa only [Int.cast_sub,sub_div] using a.sub b

theorem locked_membership {A : Banks} (a : RatedSet A)
    {z : ℕ → Site} (hx : Slope (fun n => (z n).1) x)
    (hy : Slope (fun n => (z n).2) y) (off : ∀ t ∈ grades A, x ≠ t ∧ y ≠ t)
    {d : Tile} (mem : d ∈ A) : Locked (fun n => z n ∈ (d n).sites) := by
  have cmp (f : Level) (m : f ∈ margins d) :
      Locked (fun n => f n < (z n).1) ∧ Locked (fun n => (z n).1 ≤ f n) ∧
      Locked (fun n => f n < (z n).2) ∧ Locked (fun n => (z n).2 ≤ f n) := by
    have good := (a d mem f m).grade_ok
    have clear := off (grade f) (Finset.mem_image_of_mem grade
      (show f ∈ catalog A from Finset.mem_biUnion.mpr ⟨d,mem,m⟩))
    exact ⟨good.less hx clear.1.symm,hx.le good clear.1,
      good.less hy clear.2.symm,hy.le good clear.2⟩
  have l := (cmp (fun n => (d n).xlo-1) (by simp [margins])).1
  have r := (cmp (fun n => (d n).xhi) (by simp [margins])).2.1
  have b := (cmp (fun n => (d n).ylo-1) (by simp [margins])).2.2.1
  have t := (cmp (fun n => (d n).yhi) (by simp [margins])).2.2.2
  obtain ⟨p,e⟩ := l.both (r.both (b.both t))
  refine ⟨p,?_⟩
  filter_upwards [e] with n h
  rw [← h]
  simp only [Rect.sites,mem_ofPred_eq]
  omega

#print axioms locked_membership
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
