import KiwiLean.R404.DriveCellCut

/-! Boundary relations in a cell include the colors of the boundary
vertices as their diagonal entries. The geometric statements use only
the two lattice layers on each side of an integer grid line. -/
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

def square (n : ℕ) := tile n 0

def bit (ω : Config) (b : Bool) := {x | ω x = b}

abbrev Table := Bool → Site → Site → Bool
abbrev Records := Site → Table

def record (n : ℕ) (ω : Config) : Table := fun b x y =>
  decide (x ∈ rim n ∧ y ∈ rim n ∧ Walk (square n ∩ bit ω b) x y)

def through (n : ℕ) (G : Records) (c : Site) (b : Bool) (x y : Site) : Prop :=
  G c b (-base n c + x) (-base n c + y) = true

theorem square_iff : -base n c + x ∈ square n ↔ x ∈ tile n c := by
  simp only [square,tile,base,mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,
    Prod.fst_neg,Prod.snd_neg,zero_mul,zero_add,one_mul,add_one_mul]
  omega

theorem rim_iff : -base n c + x ∈ rim n ↔ x ∈ rim n := by
  simp only [rim,base,mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg]
  constructor
  · rintro ⟨i,h|h|h|h⟩
    · exact ⟨i+c.1,Or.inl (by rw [add_mul];omega)⟩
    · exact ⟨i+c.2,Or.inr (Or.inl (by rw [add_mul];omega))⟩
    · exact ⟨i+c.1,Or.inr (Or.inr (Or.inl (by rw [add_mul];omega)))⟩
    exact ⟨i+c.2,Or.inr (Or.inr (Or.inr (by rw [add_mul];omega)))⟩
  rintro ⟨i,h|h|h|h⟩
  · exact ⟨i-c.1,Or.inl (by rw [sub_mul];omega)⟩
  · exact ⟨i-c.2,Or.inr (Or.inl (by rw [sub_mul];omega))⟩
  · exact ⟨i-c.1,Or.inr (Or.inr (Or.inl (by rw [sub_mul];omega)))⟩
  exact ⟨i-c.2,Or.inr (Or.inr (Or.inr (by rw [sub_mul];omega)))⟩

theorem neighbor (mem : x ∈ tile n c) (off : x ∉ rim n) (e : adjacent x y) :
    y ∈ tile n c := by
  have a : x.1 ≠ c.1*n := fun h => off ⟨_,Or.inl h⟩
  have b : x.2 ≠ c.2*n := fun h => off ⟨_,Or.inr (Or.inl h)⟩
  have d : x.1+1 ≠ (c.1+1)*n := fun h => off ⟨_,Or.inr (Or.inr (Or.inl h))⟩
  have f : x.2+1 ≠ (c.2+1)*n := fun h => off ⟨_,Or.inr (Or.inr (Or.inr h))⟩
  simp only [tile,mem_ofPred_eq] at mem ⊢
  rcases e with ⟨h,j⟩|⟨h,j⟩|⟨h,j⟩
  · have := abs_le.mp h.le;omega
  · have := abs_le.mp j.le;omega
  have := abs_le.mp j.le
  omega

#print axioms neighbor

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
