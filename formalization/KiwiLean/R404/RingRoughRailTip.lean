import KiwiLean.R404.RingRoughRailShared

/-! Parameters retained in the recursion. Each incoming terminal is
a macroscopic rectangle in the old domain. Its two projections avoid
the corresponding window edges, and any tie with an old boundary is
resolved by a fixed integer offset. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def xends (p : Tile) : Finset Level := {fun n => (p n).xlo-1,fun n => (p n).xhi}
def yends (p : Tile) : Finset Level := {fun n => (p n).ylo-1,fun n => (p n).yhi}

theorem marginal (p : Tile) : margins p = xends p ∪ yends p := by
  ext; simp [margins,xends,yends];tauto

structure Tip (A : Banks) (w : Seam.Window) (p : Tile) : Prop where
  rated : Rated p
  live : Live p
  long : Long p
  inside : ∀ᶠ n in atTop, (p n).sites ⊆ sites A n
  fixed : ∀ f ∈ margins p, ∀ g ∈ catalog A, grade f = grade g →
    ∃ z : ℤ, ∀ᶠ n in atTop, f n = g n + z
  clearX : ∀ f ∈ xends p, grade f ≠ w.l ∧ grade f ≠ w.r
  clearY : ∀ f ∈ yends p, grade f ≠ w.b ∧ grade f ≠ w.t

structure Regular (A : Banks) (w : Seam.Window) : Prop where
  rated : RatedSet A
  horizontal : w.l < w.r
  vertical : w.b < w.t
  free : ∀ t ∈ grades A, t ≠ w.l ∧ t ≠ w.r ∧ t ≠ w.b ∧ t ≠ w.t

variable {A : Banks} {w : Seam.Window} {p q : Tile}

theorem grade_mem {f : Level} (hp : p ∈ A) (hf : f ∈ margins p) :
    grade f ∈ grades A := Finset.mem_image_of_mem grade (Finset.mem_biUnion.mpr ⟨p,hp,hf⟩)

theorem side_levels (w : Seam.Window) {B : Banks} (sub : drawn w ∈ B) :
    w.l ∈ grades B ∧ w.r ∈ grades B ∧ w.b ∈ grades B ∧ w.t ∈ grades B := by
  have l := grade_mem (f:=fun n => (drawn w n).xlo-1) sub (by simp [margins])
  have r := grade_mem (f:=fun n => (drawn w n).xhi) sub (by simp [margins])
  have b := grade_mem (f:=fun n => (drawn w n).ylo-1) sub (by simp [margins])
  have t := grade_mem (f:=fun n => (drawn w n).yhi) sub (by simp [margins])
  have lo : Slope (fun n => (drawn w n).xlo-1) w.l := (Slope.floor w.l).add (-1)
  have hi : Slope (fun n => (drawn w n).ylo-1) w.b := (Slope.floor w.b).add (-1)
  rw [lo.grade_eq] at l
  rw [hi.grade_eq] at b
  rw [(show Slope (fun n => (drawn w n).xhi) w.r from Slope.floor w.r).grade_eq] at r
  rw [(show Slope (fun n => (drawn w n).yhi) w.t from Slope.floor w.t).grade_eq] at t
  exact ⟨l,r,b,t⟩

theorem kit_grades : grades A ⊆ grades (kit A w p q) := by
  intro t ht
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨d,h,m⟩ := Finset.mem_biUnion.mp hf
  exact grade_mem (p:=d) (by simp [kit,h]) m

theorem Plan.regular (D : Plan A w p q) (reg : Regular A w) (s : Bool) :
    Regular A (w.cut true s D.l D.u) := by
  have a := D.left
  have b := D.nonzero
  have c := D.right
  refine ⟨reg.rated,?_,?_,?_⟩
  · cases s <;> simp [Seam.Window.cut] <;> linarith
  · cases s <;> exact reg.vertical
  intro t ht
  obtain ⟨l,r,u,v⟩ := reg.free t ht
  have off := D.clear t (kit_grades ht)
  cases s
  · exact ⟨l,off.2.symm,u,v⟩
  exact ⟨off.1.symm,r,u,v⟩

theorem Plan.keep (D : Plan A w p q) {t : Tile} (old : Tip A w t)
    (mem : t ∈ kit A w p q) (s : Bool) :
    Tip A (w.cut true s D.l D.u) t := by
  refine ⟨old.rated,old.live,old.long,old.inside,old.fixed,?_,?_⟩
  · intro f hf
    have off := D.clear (grade f) (grade_mem mem (by rw [marginal];exact Finset.mem_union_left _ hf))
    cases s
    · exact ⟨(old.clearX f hf).1,off.2.symm⟩
    exact ⟨off.1.symm,(old.clearX f hf).2⟩
  cases s <;> exact old.clearY

#print axioms Plan.regular
#print axioms Plan.keep
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
