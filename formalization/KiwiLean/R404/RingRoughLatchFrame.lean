import KiwiLean.R404.RingRoughLatchPlan
import KiwiLean.R404.Dec25CorridorCofinalElbow
import KiwiLean.R404.Dec25CorridorElbowCauchy

/-! The catalog and the two transverse rows give cofinal elbow
frames. Both the four-arm estimate and the one-arm estimate used by
the elbow comparison are supplied internally. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Room
variable (R : Room)

def part (v : Quadrant) (n : ℕ) := elbowBaseDomain (drawn R.w n) (R.c n) v
def vert (b : Bool) := if b then R.horizontal else R.vertical

theorem vert_mem (b : Bool) : R.vert b ∈ catalog R.stack := by
  cases b
  · exact R.vertical_mem
  exact R.horizontal_mem

theorem vert_rate (b : Bool) :
    Slope (fun n => axisCoord b (R.c n)) (grade (R.vert b)) :=
  by
    have h : Slope (R.vert b) (grade (R.vert b)) := R.stack_rated.known ⟨_,R.vert_mem b⟩
    cases b <;> exact h

namespace Latch
variable {R : Room} (L : R.Latch)
def labels (m : ℕ) := L.count*m^9
abbrev Label (m : ℕ) := Bool × Fin (L.labels m)

def frame (v : Quadrant) (B : ℝ) (m n : ℕ) :=
  ElbowFrame (drawn R.w n) (R.c n) v (fun _ => R.walls n) (fun _ => baseLine L.y n)
    (railRadius m n) (cellsAt (meshRadius n) (1/(m:ℝ))) (cellsAt (meshRadius n) B)
    (L.labels m) (R.p n).sites (R.q n).sites

theorem frames (v : Quadrant) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, L.frame v B m n := by
  obtain ⟨e,ep,gap⟩ := R.gap
  let I := catalog R.stack
  have span : max R.w.r R.w.t+1 < L.y+1-1+L.count := by
    simpa only [add_sub_cancel_right] using L.high
  have work := cofinal_elbow_frames (I:=fun _ => ↥I) meshRadius mesh_pos mesh_big
    (drawn R.w) R.c (fun b => grade (R.vert b)) v (fun n => (R.p n).sites)
    (fun n => (R.q n).sites) (fun n _ i => i.val n) (fun _ i => grade i.val)
    (fun _ => R.stack_rated.known) R.vert_rate (show 0 < e/3 by positivity) L.count span
    (Eventually.of_forall (R.room_fixed v))
  have sub : ∀ᶠ n in atTop, ∀ b z, z ∈ (drawn R.w n).sites →
      L.y+1 ≤ (axisCoord b z:ℝ)/meshRadius n ∧
        (axisCoord b z:ℝ)/meshRadius n ≤ max R.w.r R.w.t+1 := by
    have low (a : ℝ) (ha : min R.w.l R.w.b ≤ a) : ∀ᶠ n in atTop,
        L.y+1 ≤ (baseLine a n:ℝ)/meshRadius n :=
      ((Slope.floor a).eventually_const_lt (show L.y+1 < a by linarith [L.low])).mono
        fun _ h => h.le
    have high (a : ℝ) (ha : a ≤ max R.w.r R.w.t) : ∀ᶠ n in atTop,
        (baseLine a n:ℝ)/meshRadius n ≤ max R.w.r R.w.t+1 :=
      ((Slope.floor a).eventually_lt_const (show a < max R.w.r R.w.t+1 by linarith)).mono
        fun _ h => h.le
    filter_upwards [low _ (min_le_left ..),low _ (min_le_right ..),
      high _ (le_max_left ..),high _ (le_max_right ..)] with n l d r u b z hz
    have mono : Monotone (fun k : ℤ => (k:ℝ)/meshRadius n) := fun _ _ h =>
      (div_le_div_iff_of_pos_right (mesh_pos n)).mpr (by exact_mod_cast h)
    cases b
    · exact ⟨l.trans (mono hz.1),(mono hz.2.1).trans r⟩
    exact ⟨d.trans (mono hz.2.2.1),(mono hz.2.2.2).trans u⟩
  have sep : ∀ᶠ n in atTop, ∀ x ∈ (R.p n).sites, ∀ y ∈ (R.q n).sites,
      2*(e/3) < (latticeDist x y:ℝ)/meshRadius n := by
    filter_upwards [gap] with n good x hx y hy
    exact lt_of_lt_of_le (by linarith : 2*(e/3) < e) ((le_div_iff₀ (mesh_pos n)).mpr
      (good x hx y hy))
  refine ⟨e/3,by positivity,?_⟩
  have ok := work sub sep
  rw [add_sub_cancel_right] at ok
  exact ok

#print axioms frames
end Latch
end Banks.Room
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
