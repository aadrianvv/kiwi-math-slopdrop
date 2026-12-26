import KiwiLean.R404.RingRoughRailBuffer

/-! Each used slot inherits macroscopic separation or shares a growing
piece of its child room. No assumption on paths between touching gates
is needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def Shared (A : Banks) (w : Seam.Window) (p q : Tile) := ∀ M : ℕ, ∀ᶠ n in atTop,
  Abundant (slab A w n ∩ (p n).sites ∩ (q n).sites) M

variable {A : Banks} {w : Seam.Window} {p q : Tile}

theorem Shared.symm (h : Shared A w p q) : Shared A w q p := by
  intro M
  filter_upwards [h M] with n ok
  rw [inter_right_comm]
  exact ok

namespace Plan
variable (D : Plan A w p q) {m : ℕ}

theorem separate (size : D.Geometry m) {i j : D.Label m} (opp : j.1 = !i.1) :
    Remote (D.patch m i) (D.patch m j) := by
  obtain ⟨e,ep,g⟩ := size
  refine ⟨e,ep,?_⟩
  filter_upwards [g] with n ok x hx y hy
  rw [patch,Rect.box_sites,boxAround_eq_prod] at hx hy
  have xi := hx.1
  have yj := hy.1
  have gap := ok.2.2.1
  simp only [Set.mem_Icc,pt,Seam.center,rail,opp] at xi yj
  have low : railRadius m n ≤ latticeDist x y := by
    simp only [latticeDist,siteRadius,Prod.fst_sub]
    cases h : i.1 <;> simp only [h,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
      ite_false] at xi yj <;> omega
  exact ok.1.trans (by exact_mod_cast low)

theorem either (size : D.Geometry m) (rated : RatedSet (kit A w p q))
    {i : D.Label m} (act : ∀ᶠ n in atTop, D.enable m n i)
    {t : Tile} (mem : t ∈ kit A w p q) (side : Bool) :
    Remote t (D.patch m i) ∨ Shared A (w.cut true side D.l D.u) t (D.patch m i) := by
  obtain ⟨Q,stable⟩ := locked_membership (z:=fun n => D.pt m n i) rated
    (D.xrate i) (D.yrate i) (fun _ h => ⟨D.avoids_x i h,D.avoids_y i h⟩) mem
  have span := D.rail_span size act side
  obtain ⟨e,ep,g⟩ := size
  have ok : ∀ᶠ n in atTop, ∀ x ∈ boxAround (D.pt m n i) (railWidth m n),
      x ∈ (t n).sites ↔ Q := by
    filter_upwards [stable,g,act] with n eq geo active x near
    exact (stable_tile (z:=D.pt m n i) (fixed_margin mem n) (geo.2.2.2 i.1)
      active.2 near).trans eq
  by_cases h : Q
  · right
    intro M
    filter_upwards [span M,ok,g] with n many test geo
    obtain ⟨F,big,hit⟩ := many
    refine ⟨F,big,fun z hz => ⟨⟨(hit z hz).1,?_⟩,(hit z hz).2⟩⟩
    have d := (hit z hz).2
    rw [patch,Rect.box_sites] at d
    exact (test z ((show latticeDist _ _ ≤ railRadius m n from d).trans
      (by have := geo.2.1;omega))).mpr h
  left
  refine ⟨e,ep,?_⟩
  filter_upwards [ok,g] with n test geo x hx y hy
  rw [patch,Rect.box_sites] at hy
  have distant : railWidth m n < latticeDist (D.pt m n i) x :=
    lt_of_not_ge fun near => h ((test x near).mp hx)
  have tri := latticeDist_triangle (D.pt m n i) y x
  rw [latticeDist_comm y x] at tri
  have near : latticeDist (D.pt m n i) y ≤ railRadius m n := hy
  have low : railRadius m n ≤ latticeDist x y := by have := geo.2.1;omega
  exact geo.1.trans (by exact_mod_cast low)

theorem gaps (size : D.Geometry m) (rated : RatedSet (kit A w p q))
    (far : Remote p q) (j : Slot (D.Label m)) (used : D.passes m j) :
    Remote (D.source m j) (D.sink m j) ∨
      Shared A (D.child m j) (D.source m j) (D.sink m j) := by
  rcases j with b|i|i|⟨i,j⟩
  · exact .inl far
  · exact D.either size rated (i:=i) (t:=p) used (by simp [kit]) i.1
  · exact (D.either size rated (i:=i) (t:=q) used (by simp [kit]) (!i.1)).imp
      Remote.symm Shared.symm
  obtain ⟨_,opp,_⟩ := used.exists
  exact .inl (D.separate size opp)

#print axioms gaps
end Plan
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
