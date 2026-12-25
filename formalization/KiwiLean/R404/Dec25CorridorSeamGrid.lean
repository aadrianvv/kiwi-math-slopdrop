import KiwiLean.R404.Dec25CorridorSeamWalk
import KiwiLean.R404.TriangularReservoirScale

/-! Two genuine rows of O(length/r) gates, independent of the number of
lattice sites when their physical width is fixed. Opposite-rail gate
neighborhoods are disjoint by the width of the overlap alone. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set

def center (lo hi base : ℤ) (r : ℕ) {N : ℕ} (i : Bool × Fin N) : Site :=
  (rail lo hi i.1,base+(i.2.val:ℤ)*r)

theorem row_cover {lo hi base : ℤ} {r N : ℕ} (pos : 0<r) {z : Site} {b : Bool}
    (cut : z.1=rail lo hi b) (low : base≤z.2) (high : z.2<base+((N*r:ℕ):ℤ)) :
    ∃ i : Bool × Fin N, i.1=b ∧ z∈boxAround (center lo hi base r i) r := by
  let d:ℕ:=(z.2-base).toNat
  have eqd : (d:ℤ)=z.2-base := Int.toNat_of_nonneg (by omega)
  have bd : d<N*r := by exact_mod_cast (show (d:ℤ)<((N*r:ℕ):ℤ) by omega)
  let k := d / r
  have kn : k<N := (Nat.div_lt_iff_lt_mul pos).mpr bd
  refine ⟨(b,⟨k,kn⟩),rfl,?_⟩
  have eq : d%r+k*r = d := by
    simpa only [k,mul_comm (d/r) r] using Nat.mod_add_div d r
  have rem : d%r<r := Nat.mod_lt d pos
  have coord : z.2-(base+(k:ℤ)*r)=((d%r:ℕ):ℤ) := by
    have := (by exact_mod_cast eq : ((d%r:ℕ):ℤ)+(k:ℤ)*r=(d:ℤ))
    omega
  change max (z.1-rail lo hi b).natAbs (z.2-(base+(k:ℤ)*r)).natAbs≤r
  rw [cut,sub_self,coord]
  simpa only [Int.natAbs_zero,zero_le,Int.natAbs_natCast,max_eq_right] using rem.le

theorem row_separated {lo hi base : ℤ} {r h N : ℕ} (space : (r:ℤ)+h < hi-lo)
    (i j : Bool × Fin N) (opp : j.1= !i.1) :
    Disjoint (boxAround (center lo hi base r j) r) (boxAround (center lo hi base r i) h) := by
  apply disjoint_left.mpr
  intro z zj zi
  change max (z.1-rail lo hi j.1).natAbs _ ≤r at zj
  change max (z.1-rail lo hi i.1).natAbs _ ≤h at zi
  have dj := (le_max_left ..).trans zj
  have di := (le_max_left ..).trans zi
  rcases i with ⟨b,v⟩
  cases b <;> simp only [opp,rail,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] at di dj <;> omega

#print axioms row_cover
#print axioms row_separated
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
