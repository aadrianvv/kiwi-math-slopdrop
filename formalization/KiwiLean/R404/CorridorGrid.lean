import KiwiLean.R404.CorridorFour
import KiwiLean.R404.FillCount

/-! # Two finite rows of gates at intervening radii -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks
open scoped Classical Topology
open Nolin Nolin.Gates ArmMenger Fan

def row (n r : ℕ) := (Finset.range (8*n)).image fun j : ℕ => rimAt (n*r) ((j:ℤ)*r)

variable {n r s t h m : ℕ} {u : Config} {i j x y : Site} {d : Bool}

theorem row_size (n r : ℕ) : (row n r).card ≤ 8*n :=
  Finset.card_image_le.trans (Finset.card_range ..).le

theorem row_dist (e : i ∈ row n r) : latticeDist 0 i = n*r := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp e
  have high : (k:ℤ)*r ≤ 8*((n:ℤ)*r) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.mul_le_mul_right r (Finset.mem_range.mp hk).le
  exact_mod_cast rimAt_dist (r:=(n:ℤ)*r) (by positivity : 0 ≤ (k:ℤ)*r)
    (by have := mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg r);omega)

theorem row_cover (rp : 1 ≤ r) (size : 2 ≤ n*r) (hit : latticeDist 0 x = n*r) :
    ∃ i ∈ row n r, x ∈ boxAround i (2*r) := by
  obtain ⟨lo,hi⟩ := rim_bounds size hit
  let k := (rimKey (n*r) x).toNat
  have eq : (k:ℤ) = rimKey (n*r) x := Int.toNat_of_nonneg lo
  have bd : k < 8*n*r := by
    rw [mul_assoc]
    exact_mod_cast (show (k:ℤ) < 8*↑(n*r) by omega)
  let a := k/r
  have small : a < 8*n := (Nat.div_lt_iff_lt_mul rp).mpr bd
  let i := rimAt ((n:ℤ)*r) ((a:ℤ)*r)
  have mem : i ∈ row n r := Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr small,rfl⟩
  have low : (a:ℤ)*r ≤ k := by exact_mod_cast Nat.div_mul_le_self k r
  have high : (k:ℤ) < (a:ℤ)*r+r := by
    have key := Nat.mod_add_div k r
    rw [mul_comm] at key
    exact_mod_cast (show k < a*r+r by unfold a;have := Nat.mod_lt k rp;omega)
  have key : rimKey (n*r) i = (a:ℤ)*r := by
    unfold i
    rw [← Nat.cast_mul]
    exact key_rimAt (by positivity) (by omega)
  refine ⟨i,mem,?_⟩
  change latticeDist i x ≤ 2*r
  by_contra! far
  have := (rimKey_gap (row_dist mem) hit far (by omega)).1
  omega

def good (n r h : ℕ) (u : Config) :=
  ∀ c ∈ row n r ∪ row (2*n) r, ∀ b : Bool, ¬shellArms 2 (matching u b) c (2*r+2) h

structure Scales (n r h s t : ℕ) : Prop where
  pos : 1 ≤ r
  fine : 2*r+2 ≤ h
  gap : 2*h+3 ≤ n*r
  low : s+h+3 ≤ n*r
  high : 2*n*r+h+3 ≤ t

def gate (r : ℕ) (i : Site) := boxAround i (2*r)
def rim (s : ℕ) := {x | latticeDist 0 x = s}

theorem middle (scale : Scales n r h s t) (p : Passage u s t d)
    (e : m = n ∨ m = 2*n) :
    ∃ j ∈ row m r, ∃ z ∈ gate r j, Walk (shellSites s t u d) p.entry z := by
  have lo : s+1 ≤ m*r := by
    obtain ⟨_,_,_,l,_⟩ := scale
    rcases e with rfl|rfl <;> first | omega | rw [mul_assoc];omega
  have hi : m*r < t := by
    have big := scale.high
    rw [mul_assoc] at big
    rcases e with rfl|rfl <;> first | omega | rw [mul_assoc];omega
  obtain ⟨z,key,path⟩ := walk_first_hit_radius_prefix p.trace (p.near.trans_le lo)
    (not_le.mpr (hi.trans_eq p.far.symm))
  have size : 2 ≤ m*r := by
    have := scale.low
    rcases e with rfl|rfl <;> first | omega | rw [mul_assoc];omega
  obtain ⟨j,hj,hz⟩ := row_cover scale.pos size key
  exact ⟨j,hj,z,hz,path.mono inter_subset_left⟩

#print axioms row_cover
#print axioms middle
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
