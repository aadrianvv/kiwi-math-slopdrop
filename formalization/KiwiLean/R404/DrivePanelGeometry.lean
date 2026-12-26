import KiwiLean.R404.RingRoughFreePerturb
import KiwiLean.R404.DriveSquareMap

/-! The four walls of a rhombus are exact integer segment
terminals at every mesh. Interior rectangles are separated from them. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric QuadLimit
namespace Rhombus
open Square GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

def board (k : ℕ) : Rect := ⟨-(k:ℤ),k,-(k:ℤ),k⟩

abbrev Side := Bool × Bool

def wall (k : ℕ) (s : Side) : Rect :=
  let v : ℤ := if s.2 then k else -(k:ℤ)
  if s.1 then ⟨v,v,-(k:ℤ),k⟩ else ⟨-(k:ℤ),k,v,v⟩

structure InteriorPort (k : ℕ) (P : Rect) : Prop where
  active : Active P
  xl : -(k:ℤ) < P.xlo
  xh : P.xhi < k
  yl : -(k:ℤ) < P.ylo
  yh : P.yhi < k

variable {k n : ℕ} {P : Rect}

theorem board_sites (k n : ℕ) : (stretch (board k) n).sites = sites (k*n) := by
  ext x
  simp only [board,stretch,Rect.sites,Set.mem_ofPred_eq,member,abs_le,Nat.cast_mul,neg_mul]
  tauto

theorem wall_scaled (k n : ℕ) (s : Side) : stretch (wall k s) n = wall (k*n) s := by
  rcases s with ⟨_|_,_|_⟩ <;> simp [stretch,wall]

theorem wall_inside (k : ℕ) (s : Side) : (wall k s).inside (board k) := by
  rcases s with ⟨_|_,_|_⟩ <;> simp [wall,board,Rect.inside]

theorem wall_active (k : ℕ) (s : Side) : Active (wall k s) := by
  rcases s with ⟨_|_,_|_⟩ <;> simp [wall,Exact.Active]

theorem wall_segment (kp : 0 < k) (s : Side) : Segment (wall k s) := by
  rcases s with ⟨_|_,_|_⟩ <;> simp [wall,Exact.Segment] <;> omega

theorem InteriorPort.inside (a : InteriorPort k P) : P.inside (board k) :=
  ⟨a.xl.le,a.xh.le,a.yl.le,a.yh.le⟩

theorem InteriorPort.separate (a : InteriorPort k P) (s : Side) :
    Disjoint P.sites (wall k s).sites := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨_,xl,xh,yl,yh⟩ := a
  obtain ⟨l,r,b,t⟩ := hx
  rcases s with ⟨_|_,_|_⟩ <;> simp [wall,Rect.sites] at hy <;> omega

theorem InteriorPort.segment (a : InteriorPort k P) (kp : 0 < k) (sg : Segment P)
    (s : Side) : event (board k) P (wall k s) true ∈ segments :=
  ⟨_,_,_,_,by unfold Proper board;dsimp;constructor <;> omega,
    a.inside,wall_inside _ _,sg,wall_segment kp s,a.separate s,rfl⟩

#print axioms InteriorPort.segment

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
