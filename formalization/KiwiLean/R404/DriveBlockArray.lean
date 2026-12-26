import KiwiLean.R404.DriveBlockAxis
import KiwiLean.R404.DriveReadShift
import KiwiLean.R404.DriveReadMotion

/-! Parallel arrays of blocks. Translations by three outer radii
along the diagonal keep every outer square disjoint, including across
different copies of the array. -/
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


structure Aligned (F : Finset Site) (t : ℕ) : Prop where
  sep : Separated F t
  fixed : ∃ (b : Bool) (a : ℤ), ∀ z ∈ F, coord b z = a

def displaced (F : Finset Site) (v : Site) := F.image (fun z => v+z)
def shift (t i : ℕ) := diagonal (i*(3*t))

theorem moved (sep : Separated F t) (v : Site) : Separated (displaced F v) t := by
  intro x hx y hy d
  obtain ⟨u,ux,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨w,wy,rfl⟩ := Finset.mem_image.mp hy
  have move {z w : Site} (m : z ∈ boxAround (v+w) t) : -v+z ∈ boxAround w t := by
    unfold boxAround at *
    simp only [mem_ofPred_eq] at *
    rwa [← latticeDist_add_left v,add_neg_cancel_left]
  exact disjoint_left.mpr fun _ m q =>
    disjoint_left.mp (sep ux wy (fun e => d (congrArg (v+·) e))) (move m) (move q)

theorem diff (h : Aligned F t) (p : 0 < t) (i j : ℕ) (e : i ≠ j)
    (hx : x ∈ displaced F (shift t i)) (hy : y ∈ displaced F (shift t j)) :
    Disjoint (boxAround x t) (boxAround y t) := by
  obtain ⟨b,a,f⟩ := h.fixed
  have eq {u k} (m : u ∈ displaced F (shift t k)) :
      coord b u = ↑(k*(3*t):ℕ)+a := by
    obtain ⟨u,l,rfl⟩ := Finset.mem_image.mp m
    rw [← f _ l]
    cases b <;> simp [coord,shift,diagonal]
  apply disjoint_left.mpr
  intro w m q
  have l := near_of_mem m b
  have r := near_of_mem q b
  unfold near at l r
  rw [eq hx] at l
  rw [eq hy] at r
  rcases lt_or_gt_of_ne e with lt|lt
  · have := Nat.mul_le_mul_right (3*t) lt
    rw [Nat.succ_mul] at this
    omega
  have := Nat.mul_le_mul_right (3*t) lt
  rw [Nat.succ_mul] at this
  omega

theorem packed_shifts (h : Aligned F t) (p : 0 < t) (r : ℕ) :
    Separated ((Finset.range r).biUnion fun i => displaced F (shift t i)) t := by
  intro x hx y hy e
  obtain ⟨i,_,m⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j,_,q⟩ := Finset.mem_biUnion.mp hy
  rcases eq_or_ne i j with rfl|d
  · exact moved h.sep _ m q e
  exact diff h p i j d m q

#print axioms packed_shifts

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
