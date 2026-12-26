import KiwiLean.R404.RingRoughLatchRead

/-! Rates of shifted cuts and gate centers. The normal coordinate
is pushed away from the original corner by three gluing widths.
The transverse coordinate is a rational shift of the generic phase. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Room.Latch
variable {R : Room} (L : R.Latch)
def adjusted (R : Room) (v : Quadrant) (m n : ℕ) :=
  shiftedCut (R.c n) v (radius m n)

def atRail (R : Room) (v : Quadrant) (m n : ℕ) :=
  elbowLevels (R.c n) v (radius m n)

def point (v : Quadrant) (m n : ℕ) (j : L.Label m) :=
  crossCenter (atRail R v m n) (fun _ => baseLine L.y n) (railRadius m n) j

def patch (v : Quadrant) (m : ℕ) (j : L.Label m) : Tile := fun n =>
  Rect.box (L.point v m n j) (railRadius m n)

def enabled (v : Quadrant) (m n : ℕ) (j : L.Label m) :=
  crossActive (atRail R v m n) (fun _ => baseLine L.y n) (railRadius m n) (buffer m n)
    (elbowExtra (fun _ => R.walls n) (R.c n) v (radius m n)) (R.part v n) j

def normal (R : Room) (v : Quadrant) (m : ℕ) (b : Bool) :=
  latchSlope (grade (R.vert b)) (signAxis v b) m

variable {m : ℕ}

def tang (i : L.Label m) := L.y + i.2.val*(1/(m:ℝ)^9)
def rate (v : Quadrant) (i : L.Label m) (b : Bool) :=
  if b = i.1 then normal R v m b else L.tang i

theorem radius_rate (m : ℕ) : Slope (fun n => (radius m n:ℤ)) (3/(m:ℝ)) := by
  simpa only [radius,Nat.cast_mul,Nat.cast_ofNat,Int.cast_ofNat,mul_one_div] using
    (width_slope m).mul 3

theorem buffer_rate (m : ℕ) :
    Slope (fun n => (buffer m n:ℤ)) (1/(m:ℝ)^9+1/(m:ℝ)) := by
  simpa only [buffer,Nat.cast_add,Nat.cast_ofNat] using ((radius_slope m).plus (width_slope m)).add 2

theorem shifted_rate (R : Room) (v : Quadrant) (m : ℕ) (b : Bool) :
    Slope (fun n => axisCoord b (adjusted R v m n)) (normal R v m b) := by
  have plus := (R.vert_rate b).plus (radius_rate m)
  have minus := (R.vert_rate b).minus (radius_rate m)
  rcases v with ⟨i,j⟩
  cases b <;> cases i <;> cases j <;> first | exact plus | exact minus

theorem normal_rate (R : Room) (v : Quadrant) (m : ℕ) (b : Bool) :
    Slope (fun n => atRail R v m n b) (normal R v m b) := by
  have h := shifted_rate R v m b
  rcases v with ⟨i,j⟩
  cases b <;> cases i <;> cases j <;> first | exact h | exact h.add 1

theorem tangent_rate (i : L.Label m) :
    Slope (fun n => baseLine L.y n + (i.2.val:ℤ)*railRadius m n) (L.tang i) := by
  simpa only [tang,Int.cast_natCast,baseLine] using
    (Slope.floor L.y).plus ((radius_slope m).mul i.2.val)

theorem point_rate (v : Quadrant) (i : L.Label m) (b : Bool) :
    Slope (fun n => axisCoord b (L.point v m n i)) (L.rate v i b) := by
  have h := L.tangent_rate i
  rcases i with ⟨e,j⟩
  cases b <;> cases e
  · exact normal_rate R v m false
  · exact h
  · exact h
  exact normal_rate R v m true

theorem transverse (v : Quadrant) (i : L.Label m) :
    Slope (fun n => axisCoord (!i.1) (L.point v m n i)) (L.tang i) := by
  simpa [rate] using L.point_rate v i (!i.1)

#print axioms point_rate
end Banks.Room.Latch
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
