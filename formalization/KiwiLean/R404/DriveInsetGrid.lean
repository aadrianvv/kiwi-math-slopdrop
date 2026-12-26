import KiwiLean.R404.DriveInset
import KiwiLean.R404.DriveBlockSplit

/-! Only finitely many integer grid lines are relevant to the discarded
region. Its overlap with the actual boards lies in narrow strips. -/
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

open Disclosure Disclosure.Circuit

theorem line (g : Gap n m w) {a b x : ℤ} (l : a*n ≤ x) (h : x ≤ b*n) :
    (x/n)*(n:ℤ)+w ≤ x ∧ x < (x/n)*(n:ℤ)+w+m ∨
      ∃ j ∈ Icc a b, x-(w+1) ≤ j*n ∧ j*n ≤ x+(w+1) := by
  obtain ⟨p,q,r⟩ := g
  obtain ⟨u,v⟩ := divide (n:=n) (by omega) x
  have low : a ≤ x/n := le_of_not_gt fun t =>
    v.not_ge ((mul_le_mul_of_nonneg_right t (Int.natCast_nonneg n)).trans l)
  have high : x/n ≤ b := le_of_not_gt fun t => by have := mul_gap t n;omega
  rw [add_one_mul] at v
  by_cases e : x < (x/n)*(n:ℤ)+w
  · exact Or.inr ⟨x/n,⟨low,high⟩,by omega,by omega⟩
  by_cases d : x < (x/n)*(n:ℤ)+w+m
  · exact Or.inl ⟨le_of_not_gt e,d⟩
  have less : x/n < b := lt_of_le_of_ne high fun eq => by rw [← eq] at h;omega
  refine Or.inr ⟨x/n+1,⟨by omega,less⟩,?_,?_⟩ <;> rw [add_one_mul] <;> omega

def marks (F : ι → Query) : Set ℤ := ⋃ i, Icc (F i).D.xlo (F i).D.xhi ∪
  Icc (F i).D.ylo (F i).D.yhi

theorem marks_finite [Fintype ι] (F : ι → Query) : (marks F).Finite :=
  finite_iUnion fun _ => (finite_Icc ..).union (finite_Icc ..)

def band (F : ι → Query) (n r : ℕ) (u : Bool × marks F) : Set Site :=
  {x | near u.1 (u.2.val*n) r x}

theorem cover (F : ι → Query) (g : Gap n m w) {r : ℕ} (small : w+1 ≤ r) :
    boards F n ∩ seam n m w ⊆ ⋃ j, band F n r j := by
  rintro x ⟨v,t⟩
  obtain ⟨i,a⟩ := mem_iUnion.mp v
  rcases line (a:=(F i).D.xlo) (b:=(F i).D.xhi) (x:=x.1) g a.1 a.2.1 with h|⟨j,u,l,d⟩
  · rcases line (a:=(F i).D.ylo) (b:=(F i).D.yhi) (x:=x.2) g a.2.2.1 a.2.2.2
      with q|⟨j,u,l,d⟩
    · exact False.elim (t (mem_iUnion.mpr ⟨index n x,mem_hole.mpr ⟨h.1,h.2,q⟩⟩))
    refine mem_iUnion.mpr ⟨(false,⟨j,mem_iUnion.mpr ⟨i,Or.inr u⟩⟩),?_⟩
    change x.2-r ≤ j*n ∧ j*n ≤ x.2+r
    omega
  refine mem_iUnion.mpr ⟨(true,⟨j,mem_iUnion.mpr ⟨i,Or.inl u⟩⟩),?_⟩
  change x.1-r ≤ j*n ∧ j*n ≤ x.1+r
  omega

#print axioms cover

end Inset

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
