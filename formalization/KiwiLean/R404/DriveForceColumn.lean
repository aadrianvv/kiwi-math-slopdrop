import KiwiLean.R404.DriveBlockArray

/-! Partition a column of unit segments into finitely many rows of
disjoint test blocks. The same integer labels apply at every
later dilation of the mesh. -/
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


def column (x : ℤ) (I : Finset ℤ) (p : Fin 641) (n : ℕ) :=
  (I.filter fun j => j % 641 = (p.val:ℤ)).image fun j : ℤ => (x*n,j*n)

theorem aligned (x : ℤ) (I : Finset ℤ) (p : Fin 641) (np : 0 < n) :
    Aligned (column x I p n) (320*n) := by
  refine ⟨?_,true,x*n,?_⟩
  · intro a h b g ne
    obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,v,rfl⟩ := Finset.mem_image.mp g
    have e := (Finset.mem_filter.mp u).2.trans (Finset.mem_filter.mp v).2.symm
    have d : i ≠ j := by intro eq;subst i;exact ne rfl
    refine Set.disjoint_left.mpr ?_
    intro z l r
    have one := near_of_mem l false
    have two := near_of_mem r false
    simp only [near,coord,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat] at one two
    rcases lt_or_gt_of_ne d with lt|lt
    · have diff := mul_le_mul_of_nonneg_right (by omega : i+641 ≤ j) (Int.natCast_nonneg n)
      rw [add_mul] at diff
      omega
    have diff := mul_le_mul_of_nonneg_right (by omega : j+641 ≤ i) (Int.natCast_nonneg n)
    rw [add_mul] at diff
    omega
  intro z h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  rfl

def patch (x j : ℤ) : Rect := ⟨x,x,j,j+1⟩

theorem catches (x : ℤ) (I : Finset ℤ) {j : ℤ} (h : j ∈ I) (i n : ℕ) :
    ∃ p : Fin 641, ∃ z ∈ displaced (column x I p n) (shift (320*n) i),
      (stretch (patch (x+960*i) (j+960*i)) n).sites ⊆ boxAround z (320*n/16) := by
  let p : Fin 641 := ⟨(j%641).toNat,by omega⟩
  have m : (x*n,j*n) ∈ column x I p n :=
    Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨h,by unfold p;simp;omega⟩,rfl⟩
  refine ⟨p,_,Finset.mem_image_of_mem _ m,?_⟩
  intro u b
  rw [mem_box]
  simp only [near,coord,shift,diagonal,Prod.fst_add,Prod.snd_add,patch,stretch,Rect.sites,
    mem_ofPred_eq,Bool.false_eq_true,ite_false,ite_true,Nat.cast_mul,Nat.cast_ofNat] at b ⊢
  ring_nf at b ⊢
  omega

#print axioms catches

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
