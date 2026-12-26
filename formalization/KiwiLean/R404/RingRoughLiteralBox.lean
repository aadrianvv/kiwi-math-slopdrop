import KiwiLean.R404.RingRoughLiteralAxis

/-! Deterministic clip at a moving pivot. For each of the two
original terminals, emptiness of the clip stabilizes on the full
tail, even when one edge lies on the pivot. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def Wide (d : Tile) := Spaced (fun n => (d n).xlo) (fun n => (d n).xhi) ∧
  Spaced (fun n => (d n).ylo) (fun n => (d n).yhi)

variable {l r : ℝ} {g f : Level} {p q : Tile}

theorem less_tied (a : Known f) (b : Known g)
    (ties : grade f = grade g → ∃ z : ℤ, ∀ᶠ n in atTop, f n = g n + z) :
    Locked (fun n => f n < g n) ∧ Locked (fun n => g n < f n) := by
  by_cases eq : grade f = grade g
  · obtain ⟨z,h⟩ := ties eq
    exact ⟨⟨z < 0,h.mono fun _ e => by omega⟩,⟨0 < z,h.mono fun _ e => by omega⟩⟩
  exact ⟨a.grade_ok.less b.grade_ok eq,b.grade_ok.less a.grade_ok (Ne.symm eq)⟩

theorem Pivot.overlap (h : Pivot l r p q g) (a : Bool → Bool)
    {x y : Level} (u : Known x) (v : Known y)
    (left : grade x ≠ r) (right : grade y ≠ l)
    (tieX : grade x = grade g → ∃ z : ℤ, ∀ᶠ n in atTop, x n = g n + z)
    (tieY : grade y = grade g → ∃ z : ℤ, ∀ᶠ n in atTop, y n = g n + z) :
    Locked (fun n => x n < upperCut r g a n) ∧ Locked (fun n => lowerCut l g a n < y n) := by
  constructor
  · by_cases eq : a true = true
    · simp only [upperCut,eq,ite_true]
      exact u.grade_ok.less (Slope.floor r) left
    simp only [upperCut,eq]
    exact (less_tied u h.rate tieX).1
  by_cases eq : a false = true
  · simp only [lowerCut,eq,ite_true]
    exact ((Slope.floor l).add (-1)).less v.grade_ok right.symm
  simp only [lowerCut,eq]
  exact (less_tied v h.rate tieY).2

namespace Room
variable (R : Room) (a b : Bool → Bool)

def literal : Tile := fun n =>
  ⟨lowerCut R.w.l R.vertical a n + 1, upperCut R.w.r R.vertical a n,
    lowerCut R.w.b R.horizontal b n + 1, upperCut R.w.t R.horizontal b n⟩

theorem literal_rated : Rated (R.literal a b) := by
  simp only [Rated,margins,Finset.forall_mem_insert,Finset.mem_singleton,
    forall_eq,literal,add_sub_cancel_right]
  exact ⟨⟨_,R.pivot.1.lower_rate a⟩,⟨_,R.pivot.1.upper_rate a⟩,
    ⟨_,R.pivot.2.lower_rate b⟩,⟨_,R.pivot.2.upper_rate b⟩⟩

theorem literal_wide (ha : ∃ t, a t = true) (hb : ∃ t, b t = true) : Wide (R.literal a b) :=
  ⟨R.pivot.1.positive ha,R.pivot.2.positive hb⟩

theorem literal_exact {t : Quadrant → Bool} (pat : ∀ v, t v = (a v.1 && b v.2)) :
    piece R.w R.c t =ᶠ[atTop] fun n => (R.literal a b n).sites := by
  filter_upwards [R.pivot.1.masked a,R.pivot.2.masked b] with n x y
  ext z
  have one := x z.1
  have two := y z.2
  simp only [piece,drawn,literal,Rect.sites,Set.mem_ofPred_eq,pat,Bool.and_eq_true,whichSide]
  tauto

#print axioms literal_exact
end Room
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
