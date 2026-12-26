import KiwiLean.R404.DriveRootShift
import KiwiLean.R404.DrivePanelShape

/-! A prescribed interior observer of the fixed board. Re-centering
on its exact lattice image leaves at least one full mesh unit of
macroscopic margin to every side. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit
namespace Rhombus
open Square Recenter

namespace Observer

variable {k n : ℕ} {x : Site}

def location (x : Site) (n : ℕ) : Site := (x.1*n,x.2*n)
def anchor (k : ℕ) (x : Site) := embed k (x.1,x.2)
def shifted (k : ℕ) (x : Site) (n : ℕ) := shift (sites (k*n)) (location x n)

theorem expand_anchor (kp : 0 < k) (x : Site) (n : ℕ) :
    expand (k*n) (anchor k x) = center (location x n) := by
  have pos : (0:ℝ) < k := by exact_mod_cast kp
  apply Complex.ext
  · simp only [expand,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change _ = ((location x n).1:ℝ)+(location x n).2/2
    simp only [anchor,embed,location,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
    field_simp
  simp only [expand,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  change _ = sqrt 3*((location x n).2:ℝ)/2
  simp only [anchor,embed,location,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  field_simp

structure Inside (k : ℕ) (x : Site) : Prop where
  kp : 0 < k
  xl : -(k:ℤ) < x.1
  xh : x.1 < k
  yl : -(k:ℤ) < x.2
  yh : x.2 < k

theorem inside {P : GPSPlane.Cutoff.Moment.Seam.Rect} (kp : 0 < k) (pin : InteriorPort k P) (m : x ∈ P.sites) :
    Inside k x :=
  ⟨kp,pin.xl.trans_le m.1,m.2.1.trans_lt pin.xh,pin.yl.trans_le m.2.2.1,m.2.2.2.trans_lt pin.yh⟩

namespace Inside
variable (h : Inside k x)
include h

theorem inset (n : ℕ) : sites n ⊆ shifted k x n := by
  have dim (u v : ℤ) (l : -(k:ℤ) < u) (r : u < k) (mem : |v| ≤ n) :
      |u*n+v| ≤ (↑(k*n):ℤ) := by
    rw [abs_le,Nat.cast_mul]
    have low := mul_le_mul_of_nonneg_right (show -(k:ℤ)+1 ≤ u by omega) (Int.natCast_nonneg n)
    have high := mul_le_mul_of_nonneg_right (show u ≤ (k:ℤ)-1 by omega) (Int.natCast_nonneg n)
    constructor <;> linarith only [low,high,(abs_le.mp mem).1,(abs_le.mp mem).2]
  intro y m
  have hy := member.mp m
  exact member.mpr ⟨dim _ _ h.xl h.xh hy.1,dim _ _ h.yl h.yh hy.2⟩

theorem mem (n : ℕ) : location x n ∈ sites (k*n) := by
  have z : location x n+0 ∈ sites (k*n) := h.inset n (Square.domain n).2.1
  rwa [add_zero] at z

theorem dom (n : ℕ) : Domain (shifted k x n) := Recenter.domain (Square.domain _) (h.mem n)

theorem large : Tendsto (fun n => radius (shifted k x n)) atTop atTop := by
  apply tendsto_atTop_mono _ Square.radius_big
  intro n
  obtain ⟨_,bound⟩ := tileRegion_bound (h.dom n).1
  exact crad_mono (charts n).origin (tileRegion_mono (h.inset n)) bound

theorem scale : Tendsto (fun n => k*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n h.kp) tendsto_id

#print axioms large
end Inside

end Observer
end Rhombus

end
end KiwiLean.R404.Triangular.Drive
