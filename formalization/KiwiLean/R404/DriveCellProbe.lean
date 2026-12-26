import KiwiLean.R404.DriveCellLaw
import KiwiLean.R404.DriveCellOdds
import KiwiLean.R404.DriveRimResult

/-! Identify actual boundary entries of the single-cell law with
signed segment tests on the centered rhombus. This uses all four
perimeter pieces, including corners. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

open Rhombus Rhombus.ArcRead
variable {k : ℕ} {a d : ℤ}

namespace Contact

def offset (k n : ℕ) : Site := ((k*n:ℕ),(k*n:ℕ))

def Side (k : ℕ) (P : Rect) :=
  P.xlo = P.xhi ∧ (P.xlo = -(k:ℤ) ∨ P.xlo = k) ∨
    P.ylo = P.yhi ∧ (P.ylo = -(k:ℤ) ∨ P.ylo = k)

theorem edge (side : Side k P) (h : x ∈ (stretch P n).sites) :
    offset k n + x ∈ rim (odd (k*n)) := by
  have step {a y : ℤ} (q : a = -(k:ℤ) ∨ a = k) (s : y = a*n) :
      ((k*n:ℕ):ℤ) + y = 0 ∨ ((k*n:ℕ):ℤ) + y + 1 = odd (k*n) := by
    rcases q with rfl|rfl <;> simp only [s,neg_mul,Nat.cast_mul,odd,Nat.cast_add,
      Nat.cast_one,Nat.cast_ofNat] <;> omega
  rcases side with ⟨eq,q⟩|⟨eq,q⟩
  · have s : x.1 = P.xlo*n := le_antisymm (by simpa only [stretch,eq] using h.2.1) h.1
    rcases step q s with u|u
    · exact ⟨0,Or.inl (by rw [zero_mul];exact u)⟩
    exact ⟨1,Or.inr (Or.inr (Or.inl (by rw [one_mul];exact u)))⟩
  have s : x.2 = P.ylo*n := le_antisymm (by simpa only [stretch,eq] using h.2.2.2) h.2.2.1
  rcases step q s with u|u
  · exact ⟨0,Or.inr (Or.inl (by rw [zero_mul];exact u))⟩
  exact ⟨1,Or.inr (Or.inr (Or.inr (by rw [one_mul];exact u)))⟩

theorem board_iff : offset k n + x ∈ square (odd (k*n)) ↔ x ∈ (stretch (board k) n).sites := by
  simp only [square,tile,mem_ofPred_eq,Prod.fst_zero,Prod.snd_zero,zero_mul,zero_add,one_mul,
    Rect.sites,stretch,board,neg_mul,offset,Prod.fst_add,Prod.snd_add,odd,Nat.cast_add,Nat.cast_one,
    Nat.cast_mul,Nat.cast_ofNat]
  omega

theorem walk_iff :
    Walk (square (odd (k*n)) ∩ bit ω b) (offset k n+x) (offset k n+y) ↔
      Walk ((stretch (board k) n).sites ∩ bit (shiftConfig (offset k n) ω) b) x y := by
  have eq (z) : offset k n+z ∈ square (odd (k*n)) ∩ bit ω b ↔
      z ∈ (stretch (board k) n).sites ∩ bit (shiftConfig (offset k n) ω) b := by
    rw [mem_inter_iff,board_iff]
    rfl
  constructor
  · intro w
    have h := w.add_left (-offset k n) (V:=(stretch (board k) n).sites ∩
      bit (shiftConfig (offset k n) ω) b) fun z m => (eq _).mp (by rwa [add_neg_cancel_left])
    rwa [neg_add_cancel_left,neg_add_cancel_left] at h
  exact fun w => w.add_left (offset k n) fun z m => (eq _).mpr m

#print axioms walk_iff

end Contact

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
