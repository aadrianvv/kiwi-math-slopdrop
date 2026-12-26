import KiwiLean.R404.RingRoughRailSnapshot

/-! An unused axis gets a generic interior pivot, avoiding even ties
with terminal sides. When there is an old cut, its exact digitization
is used as pivot. At both types of pivots all ties with terminals
have fixed lattice offsets. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def Offset (p : Tile) (g : Level) :=
  ∀ f ∈ margins p, grade f = grade g → ∃ z : ℤ, ∀ᶠ n in atTop, f n = g n + z

structure Pivot (l r : ℝ) (p q : Tile) (g : Level) : Prop where
  rate : Known g
  middle : grade g ∈ Ioo l r
  left : Offset p g
  right : Offset q g

variable {A : Banks} {w : Seam.Window} {p q : Tile} {l r : ℝ}

theorem choose_pivot (canon : Canonical A) (reg : Regular A w)
    (a : Tip A w p) (b : Tip A w q) (lr : l < r)
    (simple : (levels (grades A) l r).card ≤ 1) :
    ∃ g, Pivot l r p q g ∧ ∀ f ∈ catalog A, grade f ∈ Ioo l r → f =ᶠ[atTop] g := by
  by_cases hit : (levels (grades A) l r).Nonempty
  · obtain ⟨x,hx⟩ := hit
    obtain ⟨mem,mid⟩ := Finset.mem_filter.mp hx
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp mem
    refine ⟨g,⟨⟨_,reg.rated.known ⟨g,hg⟩⟩,mid,fun f hf => a.fixed f hf g hg,
      fun f hf => b.fixed f hf g hg⟩,?_⟩
    intro f hf inside
    exact canon f hf g hg (Finset.card_le_one.mp simple _
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem grade hf,inside⟩) _ hx)
  let G := grades (kit A w p q)
  obtain ⟨x,off,inside⟩ := (G.finite_toSet.countable.dense_compl ℝ).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr lr)
  have rate : Slope (baseLine x) x := Slope.floor _
  have ok (d : Tile) (mem : d ∈ kit A w p q) : Offset d (baseLine x) := by
    intro f hf h
    rw [rate.grade_eq] at h
    exact (off (h ▸ grade_mem mem hf)).elim
  refine ⟨baseLine x,⟨⟨x,rate⟩,by rw [rate.grade_eq];exact inside,
    ok p (by simp [kit]),ok q (by simp [kit])⟩,?_⟩
  intro f hf h
  exact (hit ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem grade hf,h⟩⟩).elim

theorem pivot_axis (canon : Canonical A) (reg : Regular A w)
    (a : Tip A w p) (b : Tip A w q) (lr : l < r)
    (free : ∀ t ∈ grades A, t ≠ l ∧ t ≠ r)
    (simple : (levels (grades A) l r).card ≤ 1) :
    ∃ g, Pivot l r p q g ∧ ∀ᶠ n in atTop, ∀ f ∈ catalog A,
      ∀ z : ℤ, baseLine l n ≤ z → z ≤ baseLine r n →
        decide (z ≤ f n) = axisLabel l r (grade f) (decide (g n < z)) := by
  obtain ⟨g,P,center⟩ := choose_pivot canon reg a b lr simple
  refine ⟨g,P,(eventually_all_finset (catalog A)).mpr fun f hf => ?_⟩
  have sm : Slope f (grade f) := reg.rated.known ⟨f,hf⟩
  by_cases left : grade f < l
  · filter_upwards [(sm.add 1).order (Slope.floor l) left] with n small z lo _
    change f n + 1 ≤ baseLine l n at small
    simp [axisLabel,left,show ¬z ≤ f n by omega]
  by_cases right : r < grade f
  · filter_upwards [(Slope.floor r).order sm right] with n big z _ hi
    simp [axisLabel,left,right,hi.trans (show baseLine r n ≤ f n from big)]
  obtain ⟨x,y⟩ := free _ (Finset.mem_image_of_mem grade hf)
  have mid : grade f ∈ Ioo l r := ⟨lt_of_le_of_ne (le_of_not_gt left) x.symm,
    lt_of_le_of_ne (le_of_not_gt right) y⟩
  filter_upwards [center f hf mid] with n eq z _ _
  by_cases test : g n < z
  · simp [axisLabel,left,right,eq,test,not_le_of_gt test]
  simp [axisLabel,left,right,eq,test,le_of_not_gt test]

#print axioms pivot_axis
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
