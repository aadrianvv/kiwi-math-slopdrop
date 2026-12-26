import KiwiLean.R404.DriveCellRecover

/-! Place a smaller rhombus inside every lattice unit cell with a
positive margin. All the integer terminals and all the board walls
stay outside the inserted rhombi. -/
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

namespace Inset
open White

variable {m w : ℕ}

structure Gap (n m w : ℕ) : Prop where
  pad : 0 < w
  fit : w+m < n
  fill : n ≤ m+2*w+1

def corner (n w : ℕ) (c : Site) : Site := base n c + ((w:ℤ),(w:ℤ))

def hole (n m w : ℕ) (c : Site) := {x : Site | -corner n w c+x ∈ square m}

def seam (n m w : ℕ) := (⋃ c, hole n m w c)ᶜ

theorem mem_hole :
    x ∈ hole n m w c ↔
      c.1*n+w ≤ x.1 ∧ x.1 < c.1*n+w+m ∧ c.2*n+w ≤ x.2 ∧ x.2 < c.2*n+w+m := by
  simp only [hole,corner,square,tile,base,mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Prod.fst_zero,
    Prod.snd_zero,Prod.fst_neg,Prod.snd_neg,zero_mul,zero_add,one_mul]
  omega

theorem included (g : Gap n m w) : hole n m w c ⊆ tile n c := by
  intro x h
  obtain ⟨p,q,_⟩ := g
  rw [mem_hole] at h
  simp only [tile,mem_ofPred_eq,add_one_mul]
  omega

theorem away {a i j : ℤ} (l : i*n < a) (r : a < (i+1)*n) : a ≠ j*n := by
  intro h
  rcases le_or_gt j i with k|k
  · exact l.not_ge (h.le.trans (mul_le_mul_of_nonneg_right k (Int.natCast_nonneg n)))
  exact r.not_ge ((mul_le_mul_of_nonneg_right k (Int.natCast_nonneg n)).trans h.ge)

theorem clear (g : Gap n m w) (h : x ∈ hole n m w c) : x ∉ rim n := by
  obtain ⟨p,q,_⟩ := g
  rw [mem_hole] at h
  rintro ⟨i,u|u|u|u⟩
  · exact away (i:=c.1) (by omega) (by rw [add_one_mul];omega) u
  · exact away (i:=c.2) (by omega) (by rw [add_one_mul];omega) u
  · exact away (i:=c.1) (by omega) (by rw [add_one_mul];omega) u
  exact away (i:=c.2) (by omega) (by rw [add_one_mul];omega) u

theorem fixed (g : Gap n m w) (r : x ∈ rim n) : x ∈ seam n m w := by
  intro h
  obtain ⟨c,b⟩ := mem_iUnion.mp h
  exact clear g b r

theorem fills (g : Gap n m w) (h : x ∈ hole n m w c) (d : x ∈ (stretch D n).sites) :
    hole n m w c ⊆ (stretch D n).sites :=
  (included g).trans (tile_subset (included g h) d (clear g h))

#print axioms fills

end Inset

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
