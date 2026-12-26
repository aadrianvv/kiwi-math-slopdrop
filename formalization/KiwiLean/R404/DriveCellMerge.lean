import KiwiLean.R404.DriveCellCollapse

/-! The same boundary operation also merges a block of m by m
independent rhombi of side length n into one rhombus of side m*n. -/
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

variable {G : Records} {a : Sheets}

open Relation
variable {V : Set Site}

variable {m : ℕ}

theorem rim_mul : rim (m*n) ⊆ rim n := by
  rintro x ⟨i,h⟩
  refine ⟨i*m,?_⟩
  simpa only [Nat.cast_mul,mul_assoc] using h

theorem subinterval {u v i : ℤ} (l : 0 ≤ u) (h : u < (m:ℤ)*n)
    (a : i*n ≤ u) (d : u < (i+1)*n) (s : i*n ≤ v) (t : v < (i+1)*n) :
    0 ≤ v ∧ v < (m:ℤ)*n := by
  have pos : 0 ≤ i := le_of_not_gt fun k => by
    have := mul_le_mul_of_nonneg_right (show i+1 ≤ 0 by omega) (Int.natCast_nonneg n)
    rw [zero_mul] at this
    omega
  have hi : i < m :=
    lt_of_not_ge fun k => h.not_ge ((mul_le_mul_of_nonneg_right k (Int.natCast_nonneg n)).trans a)
  exact ⟨(mul_nonneg pos (Int.natCast_nonneg n)).trans s,
    t.trans_le (mul_le_mul_of_nonneg_right hi (Int.natCast_nonneg n))⟩

theorem subcell (mem : x ∈ tile n c) (inside : x ∈ square (m*n)) :
    tile n c ⊆ square (m*n) := by
  intro y h
  simp only [square,tile,mem_ofPred_eq,Prod.fst_zero,Prod.snd_zero,
    zero_mul,zero_add,one_mul,Nat.cast_mul] at inside ⊢
  obtain ⟨l,r⟩ := subinterval inside.1 inside.2.1 mem.1 mem.2.1 h.1 h.2.1
  exact ⟨l,r,subinterval inside.2.2.1 inside.2.2.2 mem.2.2.1 mem.2.2.2 h.2.2.1 h.2.2.2⟩

def merge (m n : ℕ) (G : Records) : Table := fun b x y =>
  decide (x ∈ rim (m*n) ∧ y ∈ rim (m*n) ∧ route n G (square (m*n)) b x y)

theorem merge_exact (m : ℕ) (p : 0 < n) (a : Sheets) :
    merge m n (tables n a) = record (m*n) (sample n a) := by
  funext b x y
  apply Bool.eq_iff_iff.mpr
  simp only [merge,record,decide_eq_true_eq]
  refine and_congr_right fun h => and_congr_right fun j => ⟨expand p,?_⟩
  exact compress (fun {_ _} mem inside _ => subcell mem inside) p (rim_mul h) (rim_mul j)

#print axioms merge_exact

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
