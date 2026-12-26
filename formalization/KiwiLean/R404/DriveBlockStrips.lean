import KiwiLean.R404.DriveBlockArray

/-! Nine colors of squares cover an arbitrary finite portion of an
axis-parallel strip of half-width w. Within each color the outer
squares of radius 4w are disjoint. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

open KiwiLean.R404.GPSRoom

variable {B : Set Config} {U : Set Site} {F : Finset Site}

namespace Circuit
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {r t : ℕ} {S V : Set Site}


def Strip (b : Bool) (a : ℤ) (w : ℕ) (U : Set Site) := ∀ x ∈ U, near b a w x

def code (b : Bool) (w : ℕ) (x : Site) := coord (!b) x / w

def batch (b : Bool) (w : ℕ) (x : Site) : Fin 9 :=
  ⟨(code b w x % 9).toNat,by omega⟩

def spot (b : Bool) (a : ℤ) (w : ℕ) (x : Site) : Site :=
  if b then (a,code b w x*w) else (code b w x*w,a)

theorem transverse (b : Bool) (a : ℤ) (w : ℕ) (x : Site) :
    coord b (spot b a w x) = a := by cases b <;> simp [coord,spot]

theorem axial (b : Bool) (a : ℤ) (w : ℕ) (x : Site) :
    coord (!b) (spot b a w x) = code b w x*w := by cases b <;> simp [coord,spot]

theorem in_spot {a : ℤ} {w : ℕ} (p : 0 < w) (h : near b a w x) :
    x ∈ boxAround (spot b a w x) (4*w/4) := by
  rw [mem_box,show 4*w/4 = w by omega]
  have q := marked x (!b) p
  cases b <;> simp [near,spot,coord,code] at h q ⊢ <;> omega

theorem batch_sep {a : ℤ} {w : ℕ} (p : 0 < w)
    (same : batch b w x = batch b w y)
    (diff : spot b a w x ≠ spot b a w y) :
    Disjoint (boxAround (spot b a w x) (4*w)) (boxAround (spot b a w y) (4*w)) := by
  have neq : code b w x ≠ code b w y := by
    intro e
    apply diff
    unfold spot
    rw [e]
  have eq : (code b w x % 9).toNat = (code b w y % 9).toNat := congrArg Fin.val same
  have jump : code b w x+9 ≤ code b w y ∨ code b w y+9 ≤ code b w x := by omega
  apply disjoint_left.mpr
  intro u m q
  have one := near_of_mem m (!b)
  have two := near_of_mem q (!b)
  unfold near at one two
  rw [axial,Nat.cast_mul,Nat.cast_ofNat] at one two
  rcases jump with l|l <;> have h := mul_le_mul_of_nonneg_right l (Int.natCast_nonneg w) <;>
    rw [add_mul] at h <;> omega

#print axioms batch_sep

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
