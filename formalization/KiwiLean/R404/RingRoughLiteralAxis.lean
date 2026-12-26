import KiwiLean.R404.RingRoughLatchSnapshot

/-! A Cartesian mask gives a single interval on each axis. A nonempty
mask has a positive physical length, regardless of which half of the
pivot is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def lowerCut (l : ℝ) (g : Level) (a : Bool → Bool) : Level := fun n =>
  if a false then baseLine l n - 1 else g n

def upperCut (r : ℝ) (g : Level) (a : Bool → Bool) : Level := fun n =>
  if a true then baseLine r n else g n

variable {l r : ℝ} {g f : Level} {p q : Tile}

theorem Slope.wide {x y : ℝ} (a : Slope f x) (b : Slope g y) (lt : x < y) :
    Spaced f g := by
  refine ⟨(y-x)/2,by linarith,?_⟩
  unfold Slope at *
  filter_upwards [(b.sub a).eventually_const_lt (show (y-x)/2 < y-x by linarith)] with n big
  exact ((le_div_iff₀ (mesh_pos n)).mp (by simpa only [sub_div] using big.le))

namespace Pivot
variable (h : Pivot l r p q g)

include h

theorem internal : ∀ᶠ n in atTop, baseLine l n ≤ g n ∧ g n < baseLine r n := by
  filter_upwards [(Slope.floor l).order h.rate.grade_ok h.middle.1,
    (h.rate.grade_ok.add 1).order (Slope.floor r) h.middle.2] with n a b
  exact ⟨a,show g n < ⌊r*meshRadius n⌋ by omega⟩

theorem masked (a : Bool → Bool) :
    ∀ᶠ n in atTop, ∀ z : ℤ,
      (lowerCut l g a n + 1 ≤ z ∧ z ≤ upperCut r g a n) ↔
      baseLine l n ≤ z ∧ z ≤ baseLine r n ∧ a (decide (g n < z)) = true := by
  filter_upwards [h.internal] with n ok z
  cases ex : a false <;> cases ey : a true <;> by_cases lt : g n < z <;>
    simp [lowerCut,upperCut,ex,ey,lt] <;> omega

theorem lower_rate (a : Bool → Bool) :
    Slope (lowerCut l g a) (if a false then l else grade g) := by
  unfold lowerCut
  split
  next e =>
    exact (Slope.floor l).add (-1)
  next e =>
    exact h.rate.grade_ok

theorem upper_rate (a : Bool → Bool) :
    Slope (upperCut r g a) (if a true then r else grade g) := by
  unfold upperCut
  split
  next e =>
    exact Slope.floor r
  next e =>
    exact h.rate.grade_ok

theorem positive {a : Bool → Bool} (live : ∃ t, a t = true) :
    Spaced (fun n => lowerCut l g a n + 1) (upperCut r g a) := by
  apply ((h.lower_rate a).add 1).wide (h.upper_rate a)
  obtain ⟨t,yes⟩ := live
  have x := h.middle.1
  have y := h.middle.2
  cases t <;> simp only [yes,ite_true] <;> split <;> linarith

#print axioms masked
#print axioms positive
end Pivot
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
