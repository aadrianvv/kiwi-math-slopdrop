import KiwiLean.R404.DriveBlockMoment

/-! Packing disjoint square blocks in an axis-aligned strip. Division
by the radius marks one common grid point in each block. If all blocks
meet a specified axis level, just one coordinate of that point suffices. -/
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


def coord (b : Bool) (x : Site) := if b then x.1 else x.2

def near (b : Bool) (a : ℤ) (t : ℕ) (z : Site) :=
  coord b z - t ≤ a ∧ a ≤ coord b z + t

theorem mem_box : x ∈ boxAround z t ↔ near true x.1 t z ∧ near false x.2 t z := by
  rw [boxAround_eq_prod]
  rw [mem_prod,mem_Icc,mem_Icc]
  rfl

theorem near_of_mem (h : x ∈ boxAround z t) (b : Bool) : near b (coord b x) t z := by
  cases b
  · exact (mem_box.mp h).2
  exact (mem_box.mp h).1

theorem marked (z : Site) (b : Bool) (p : 0 < t) :
    near b ((coord b z / t)*t) t z := by
  have pair := Mosaic.divide p (coord b z)
  rw [add_one_mul] at pair
  unfold near
  omega

theorem near_bound (h : x ∈ boxAround z t) (d : x ∈ boxAround 0 (n*t)) (p : 0 < t) (b : Bool) :
    coord b z / t ∈ Icc (-((n:ℤ)+1)) (n+1) := by
  have q := near_of_mem h b
  have v := near_of_mem d b
  have low : (0:ℤ) < t := by exact_mod_cast p
  have eq : coord b 0 = 0 := by simp [coord]
  unfold near at q v
  rw [eq,Nat.cast_mul] at v
  rw [mem_Icc,Int.le_ediv_iff_mul_le low,Int.ediv_le_iff_le_mul low]
  simp only [neg_mul,add_one_mul]
  omega

theorem meet (sep : Separated F t) (hx : x ∈ F) (hy : y ∈ F) {a d : ℤ}
    (l : near b a t x) (r : near b a t y) (u : near (!b) d t x) (v : near (!b) d t y) :
    x = y := by
  by_contra e
  have off := Set.disjoint_left.mp (sep hx hy e)
  cases b
  · exact off ((mem_box (x:=(d,a))).mpr ⟨u,l⟩) (mem_box.mpr ⟨v,r⟩)
  exact off ((mem_box (x:=(a,d))).mpr ⟨l,u⟩) (mem_box.mpr ⟨r,v⟩)

#print axioms near_bound
#print axioms meet

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
